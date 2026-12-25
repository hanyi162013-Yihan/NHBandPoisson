module

public import NHBandPoisson.CrossoverConeRadialLaplacian
public import NHBandPoisson.CrossoverCholeskyEulerGenerator
public import Mathlib.Analysis.Calculus.LogDeriv

/-! The logarithmic-coordinate drift of the radial cone generator is the
logarithmic derivative of the exponential Weyl denominator. The same
coefficient results from the diagonal Cholesky drift and the
pairwise shear terms. -/

@[expose] public noncomputable section

open Function Filter
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "V[" k "]" => Fin k→ℝ

/-- The radial drift in a single logarithmic eigenvalue, with the
sum over neighbors split into those above and below it. -/
def crossoverConeSpectralWeylDrift {k : ℕ} (x : V[k]) (i : Fin k) : ℝ :=
  -ginibreWeylFrequencyCenter k +
    (∑ j ∈ Finset.Ioi i, Real.exp (x i)/(Real.exp (x i)-Real.exp (x j)))+
    (∑ j ∈ Finset.Iio i, Real.exp (x i)/(Real.exp (x i)-Real.exp (x j)))

private theorem hasDerivAt_crossoverCoordinateUpdate {k : ℕ}
    (x : V[k]) (i j : Fin k) :
    HasDerivAt (fun t : ℝ ↦ update x i t j) (if j=i then 1 else 0) (x i) := by
  by_cases hj : j=i
  · subst j
    simpa only [update_self,ite_true] using hasDerivAt_id' (x i)
  · simpa only [update_of_ne hj,ite_eq_right hj] using hasDerivAt_const (x i) (x j)

private theorem sum_crossoverWeylCoordinateTerms {k : ℕ} (i : Fin k) (g : Fin k→ℝ) :
    (∑ a : Fin k,∑ b ∈ Finset.Ioi a,
      if a=i then g b else if b=i then g a else 0) =
      (∑ b ∈ Finset.Ioi i,g b)+(∑ a ∈ Finset.Iio i,g a) := by
  classical
  have h₁ (a : Fin k) :
      (∑ b ∈ Finset.Ioi a,if a=i then g b else if b=i then g a else 0) =
        if a=i then (∑ b ∈ Finset.Ioi i,g b) else if a < i then g a else 0 := by
    by_cases ha : a=i
    · subst a
      simp
    · simp only [ha,ite_false,Finset.sum_ite_eq',Finset.mem_Ioi]
  simp_rw [h₁]
  have h₂ (a : Fin k) :
      (if a=i then (∑ b ∈ Finset.Ioi i,g b) else if a < i then g a else 0) =
        (if a=i then (∑ b ∈ Finset.Ioi i,g b) else 0)+(if a < i then g a else 0) := by
    by_cases ha : a=i
    · subst a
      simp
    · simp [ha]
  simp_rw [h₂]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i),← Finset.sum_filter]
  have he : Finset.univ.filter (fun a : Fin k ↦ a < i) = Finset.Iio i := by
    ext a
    simp
  rw [he]

set_option maxHeartbeats 1000000 in
theorem logDeriv_crossoverConeWeylDenominator_coordinate {k : ℕ} {x : V[k]}
    (hx : StrictMono x) (i : Fin k) :
    logDeriv (fun t ↦ crossoverConeWeylDenominator (update x i t)) (x i)=
      crossoverConeSpectralWeylDrift x i := by
  let ρ := ginibreWeylFrequencyCenter k
  let W (t : ℝ) := Real.exp (-ρ*(∑ j : Fin k,update x i t j))
  let E (j : Fin k) (t : ℝ) := Real.exp (update x i t j)
  let R (a b : Fin k) (t : ℝ) := E b t-E a t
  let V (a : Fin k) (t : ℝ) := ∏ b ∈ Finset.Ioi a,R a b t
  have hWeyl (t : ℝ) : crossoverConeWeylDenominator (update x i t)=W t*(∏ a,V a t) := by
    rw [crossoverConeWeylDenominator_eq_vandermonde,Matrix.det_vandermonde]
  have hSum : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin k,update x i t j) 1 (x i) := by
    have hs := HasDerivAt.fun_sum (fun j (_ : j∈Finset.univ) ↦
      hasDerivAt_crossoverCoordinateUpdate x i j)
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hs
  have hWd : HasDerivAt W (W (x i)*(-ρ)) (x i) := by
    simpa only [W,mul_one] using (hSum.const_mul (-ρ)).exp
  have hW₀ : W (x i)≠0 := Real.exp_ne_zero _
  have hWL : logDeriv W (x i)= -ρ := by
    rw [logDeriv_apply,hWd.deriv,mul_div_cancel_left₀ _ hW₀]
  have hEd (j : Fin k) : HasDerivAt (E j) (Real.exp (x j)*(if j=i then 1 else 0)) (x i) := by
    have h := (hasDerivAt_crossoverCoordinateUpdate x i j).exp
    simpa only [E,update_eq_self] using h
  have hR₀ (a b : Fin k) (hab : b∈Finset.Ioi a) : R a b (x i)≠0 := by
    have hab' : a<b := Finset.mem_Ioi.mp hab
    exact sub_ne_zero.mpr (by
      change Real.exp (update x i (x i) b)≠Real.exp (update x i (x i) a)
      rw [update_eq_self]
      exact (Real.exp_lt_exp.mpr (hx hab')).ne')
  have hRd (a b : Fin k) : HasDerivAt (R a b)
      (Real.exp (x b)*(if b=i then 1 else 0)-Real.exp (x a)*(if a=i then 1 else 0)) (x i) :=
    (hEd b).sub (hEd a)
  have hV₀ (a : Fin k) : V a (x i)≠0 := Finset.prod_ne_zero_iff.mpr (hR₀ a)
  have hVd (a : Fin k) : DifferentiableAt ℝ (V a) (x i) :=
    DifferentiableAt.fun_finsetProd (fun b _ ↦ (hRd a b).differentiableAt)
  have hR (a b : Fin k) (hab : b∈Finset.Ioi a) :
      logDeriv (R a b) (x i) =
        if a=i then Real.exp (x i)/(Real.exp (x i)-Real.exp (x b)) else
        if b=i then Real.exp (x i)/(Real.exp (x i)-Real.exp (x a)) else 0 := by
    rw [logDeriv_apply,(hRd a b).deriv]
    change _/(Real.exp (update x i (x i) b)-Real.exp (update x i (x i) a))=_
    rw [update_eq_self]
    by_cases ha : a=i
    · subst a
      have hb : b≠i := (Finset.mem_Ioi.mp hab).ne'
      simp only [hb,ite_false,ite_true,mul_zero,mul_one,zero_sub]
      rw [← neg_div_neg_eq (Real.exp (x i)) (Real.exp (x i)-Real.exp (x b)),neg_sub,neg_div]
    · by_cases hb : b=i
      · subst b
        simp [ha]
      · simp [ha,hb]
  have hSumV :
      logDeriv (fun t ↦ ∏ a,V a t) (x i)=
        (∑ a : Fin k,∑ b ∈ Finset.Ioi a,logDeriv (R a b) (x i)) := by
    rw [logDeriv_fun_prod (fun a _ ↦ hV₀ a) (fun a _ ↦ hVd a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact logDeriv_fun_prod (hR₀ a) (fun b _ ↦ (hRd a b).differentiableAt)
  simp_rw [hWeyl]
  rw [logDeriv_fun_mul (x i) hW₀
    (Finset.prod_ne_zero_iff.mpr (fun a _ ↦ hV₀ a)) hWd.differentiableAt
    (DifferentiableAt.fun_finsetProd fun a _ ↦ hVd a),hWL,hSumV]
  have hEq :
      (∑ a : Fin k,∑ b ∈ Finset.Ioi a,logDeriv (R a b) (x i)) =
      ∑ a : Fin k,∑ b ∈ Finset.Ioi a,
        if a=i then Real.exp (x i)/(Real.exp (x i)-Real.exp (x b))
        else if b=i then Real.exp (x i)/(Real.exp (x i)-Real.exp (x a)) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl (hR a)
  rw [hEq,sum_crossoverWeylCoordinateTerms]
  unfold crossoverConeSpectralWeylDrift ρ
  ring

theorem crossoverConeRadialLaplacian_eq_flat_add_spectral_drift {k : ℕ}
    (f : V[k]→ℝ) {x : V[k]} (hx : StrictMono x) (hf : ContDiffAt ℝ 2 f x) :
    (1/2:ℝ)*crossoverConeRadialLaplacian f x =
      (1/2:ℝ)*crossoverConeFlatLaplacian f x+
      ∑ i, crossoverConeSpectralWeylDrift x i*deriv (fun t ↦ f (update x i t)) (x i) := by
  let w := crossoverConeWeylDenominator x
  have hw : w≠0 := (crossoverConeWeylDenominator_pos hx).ne'
  have hF (i : Fin k) : ContDiffAt ℝ 2 (fun t ↦ f (update x i t)) (x i) := by
    have hf' : ContDiffAt ℝ 2 f (update x i (x i)) := by simpa only [update_eq_self] using hf
    exact hf'.comp (x i) (contDiff_update 2 x i).contDiffAt
  have hW (i : Fin k) : DifferentiableAt ℝ (fun t ↦ crossoverConeWeylDenominator (update x i t)) (x i) :=
    (((contDiff_crossoverConeWeylDenominator (n:=2)).comp (contDiff_update 2 x i)).differentiable
      (by norm_num)).differentiableAt
  have hW₁ (i : Fin k) : deriv (fun t ↦ crossoverConeWeylDenominator (update x i t)) (x i)=
      crossoverConeSpectralWeylDrift x i*w := by
    apply (div_eq_iff hw).mp
    have h := logDeriv_crossoverConeWeylDenominator_coordinate hx i
    simpa only [logDeriv_apply,update_eq_self,w] using h
  have hFlux (i : Fin k) :
      deriv (fun y ↦ (crossoverConeWeylDenominator (update x i y))^2*
        deriv (fun z ↦ f (update x i z)) y) (x i)=
      (2*w^2)*(crossoverConeSpectralWeylDrift x i*deriv (fun t ↦ f (update x i t)) (x i))+
        w^2*deriv (deriv fun t ↦ f (update x i t)) (x i) := by
    have hF' := ((hF i).derivWithin (m:=1) le_rfl).differentiableAt_one
    let W (y : ℝ) := crossoverConeWeylDenominator (update x i y)
    let F (y : ℝ) := f (update x i y)
    change deriv ((fun y ↦ W y^2)*deriv F) (x i) = _
    have hW' : HasDerivAt W (crossoverConeSpectralWeylDrift x i*w) (x i) := by
      exact (hW₁ i) ▸ (hW i).hasDerivAt
    rw [((hW'.fun_pow 2).mul hF'.hasDerivAt).deriv]
    have hWx : W (x i)=w := by simp only [W,w,update_eq_self]
    rw [hWx]
    norm_num
    ring
  unfold crossoverConeRadialLaplacian crossoverConeFlatLaplacian
  simp_rw [hFlux]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change 1/2*(_/w^2) = _
  field_simp
  ring

/-- The drift resulting from lower-triangular shear pairs at a diagonal
point, including the diagonal part of the orthonormal Cholesky flow. -/
def crossoverConeCholeskySpectralDrift {k : ℕ} (x : V[k]) (i : Fin k) : ℝ :=
  ginibreWeylFrequencyCenter k-(i.val:ℝ)+
    (∑ j ∈ Finset.Ioi i, Real.exp (x j)/(Real.exp (x i)-Real.exp (x j)))+
    (∑ j ∈ Finset.Iio i, Real.exp (x i)/(Real.exp (x i)-Real.exp (x j)))

theorem crossoverConeCholeskySpectralDrift_eq_radial {k : ℕ} {x : V[k]} (hx : StrictMono x) (i : Fin k) :
    crossoverConeCholeskySpectralDrift x i=crossoverConeSpectralWeylDrift x i := by
  have h (j : Fin k) (hj : j∈Finset.Ioi i) :
      Real.exp (x j)/(Real.exp (x i)-Real.exp (x j))=
      Real.exp (x i)/(Real.exp (x i)-Real.exp (x j))-1 := by
    have hd : Real.exp (x i)-Real.exp (x j)≠0 :=
      sub_ne_zero.mpr (Real.exp_lt_exp.mpr (hx (Finset.mem_Ioi.mp hj))).ne
    field_simp
    ring
  unfold crossoverConeCholeskySpectralDrift crossoverConeSpectralWeylDrift
  rw [Finset.sum_congr rfl h,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Fin.card_Ioi]
  rw [Nat.cast_sub (by have := i.isLt; omega : i.val≤k-1),
    Nat.cast_sub (by have := i.isLt; omega : 1≤k),Nat.cast_one]
  unfold ginibreWeylFrequencyCenter
  ring

end NHBandPoisson
