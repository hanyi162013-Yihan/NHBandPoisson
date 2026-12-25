module

public import NHBandPoisson.CrossoverSchurPinRegularizedDet
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The determinant deviates from one quadratically in Hilbert–Schmidt
norm when its linear trace vanishes. The constant is independent of
the dimension. -/

@[expose] public noncomputable section

open Matrix Polynomial Metric Filter
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

theorem norm_det_one_add_sub_one_le_of_trace_zero (K : M) (hT : K.trace=0) {x : ℝ}
    (hx : 0<x) (hF : ginibreComplexFrobeniusSq K ≤ x) :
    ‖(1+K).det-1‖ ≤ x*(Real.exp ((x+1)/2)+1) := by
  let p := ((1:Matrix ι ι ℂ[X]) + (X:ℂ[X]) • K.map Polynomial.C).det
  have hp (z : ℂ) : p.eval z = (1+z • K).det := by
    change (Polynomial.evalRingHom z) _=_
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simp only [Polynomial.eval_zero,Polynomial.eval_one] <;> ring
  have h0 : p.eval 0 = 1 := by simp [hp]
  have h1 : p.eval 1 = (1+K).det := by simp [hp]
  have hd : HasDerivAt (fun z : ℂ ↦ p.eval z) 0 0 := by
    have h := p.hasDerivAt (0:ℂ)
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at h
    simpa only [zero_add,Nat.cast_one,mul_one,p,Matrix.coeff_det_one_add_X_smul_one,hT,zero_mul] using h
  let R := Real.sqrt (1+1/x)
  have hR : 0<R := Real.sqrt_pos.mpr (by positivity)
  have hs : R^2=1+1/x := Real.sq_sqrt (by positivity)
  have hR₁ : 1<R := by nlinarith [one_div_pos.mpr hx]
  let A := Real.exp ((x+1)/2)+1
  have hmap : Set.MapsTo (fun z : ℂ ↦ p.eval z) (ball 0 R) (closedBall (p.eval 0) A) := by
    intro z hz
    have hn : ‖z‖<R := by simpa [mem_ball,dist_zero_right] using hz
    apply mem_closedBall.mpr
    rw [dist_eq_norm,h0]
    apply (norm_sub_le _ _).trans
    change ‖p.eval z‖+‖(1:ℂ)‖ ≤ Real.exp ((x+1)/2)+1
    rw [norm_one,hp]
    apply add_le_add_left
    apply (norm_det_one_add_le_exp_ginibreTraceFrobenius (z • K)).trans
    apply Real.exp_le_exp.mpr
    have hE : ginibreComplexFrobeniusSq (z • K)=‖z‖^2*ginibreComplexFrobeniusSq K := by
      simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
    rw [Matrix.trace_smul,hT,smul_zero,Complex.zero_re,zero_add,hE]
    have hb := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn.le 2) hF (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg R)
    rw [hs,add_mul,one_mul,one_div_mul_cancel hx.ne'] at hb
    linarith
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1)
    (fun z _ ↦ (p.hasDerivAt z).differentiableAt.differentiableWithinAt) hmap
    (by simpa only [pow_one,sub_zero,smul_zero] using hd.isLittleO.norm_right)
    (z:=(1:ℂ)) (by simpa [mem_ball,dist_zero_right] using hR₁)
  rw [h0,h1,dist_eq_norm,dist_zero_right,norm_one] at h
  apply h.trans
  change A*(1/R)^2 ≤ x*A
  rw [mul_comm x A,div_pow,one_pow,hs]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp
  linarith


theorem abs_normSq_det_one_add_sub_one_le_of_trace_zero (K : M) (hT : K.trace=0) {x : ℝ}
    (hx : 0≤x) (hF : ginibreComplexFrobeniusSq K≤x) :
    |‖(1+K).det‖^2-1| ≤ (2*(Real.exp (1/2)+1))*x*Real.exp x := by
  rcases hx.eq_or_lt with hx₀|hx₁
  · have hz : K=0 := by
      ext i j
      have hi : ‖K i j‖^2 ≤ ∑ p : ι, ‖K p j‖^2 := Finset.single_le_sum
        (f:=fun p : ι ↦ ‖K p j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hj : (∑ p : ι, ‖K p j‖^2) ≤ ginibreComplexFrobeniusSq K := Finset.single_le_sum
        (f:=fun j : ι ↦ ∑ p : ι, ‖K p j‖^2) (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ j)
      exact norm_eq_zero.mp (by nlinarith only [hi.trans (hj.trans hF),hx₀,norm_nonneg (K i j)])
    simp [hz,← hx₀]
  let d := (1+K).det
  let E := Real.exp (x/2)
  let T := Real.exp (1/2)
  have hE : 1≤E := Real.one_le_exp (by positivity)
  have hT₀ : 0≤T := Real.exp_nonneg _
  have hD : ‖d‖ ≤ E := by
    apply (norm_det_one_add_le_exp_ginibreTraceFrobenius K).trans
    rw [hT,Complex.zero_re,zero_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd : |‖d‖-1| ≤ ‖d-1‖ := by simpa using abs_norm_sub_norm_le d (1:ℂ)
  have hSub := norm_det_one_add_sub_one_le_of_trace_zero K hT hx₁ hF
  have hExp : Real.exp ((x+1)/2)=T*E := by
    rw [show (x+1)/2=1/2+x/2 by ring,Real.exp_add]
  have h₁ : ‖d-1‖ ≤ x*((T+1)*E) := by
    apply hSub.trans
    rw [hExp]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hx
  have h₂ : ‖d‖+1≤2*E := by linarith
  have hEE : E*E=Real.exp x := by
    rw [← Real.exp_add,show x/2+x/2=x by ring]
  change |‖d‖^2-1| ≤ _
  calc
    _ = |‖d‖-1| * (‖d‖+1) := by rw [show ‖d‖^2-1=(‖d‖-1)*(‖d‖+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤‖d‖+1)]
    _ ≤ (x*((T+1)*E))*(2*E) := mul_le_mul (hd.trans h₁) h₂ (by positivity) (by positivity)
    _ = _ := by rw [← hEE]; dsimp only [T]; ring

theorem abs_normSq_det_add_sub_le_of_relative_trace_zero (C D : M) (hC : IsUnit C.det)
    (hT : (C⁻¹*D).trace=0) {x : ℝ} (hx : 0≤x) (hF : ginibreComplexFrobeniusSq (C⁻¹*D)≤x) :
    |‖(C+D).det‖^2-‖C.det‖^2| ≤ ‖C.det‖^2*(2*(Real.exp (1/2)+1)*x*Real.exp x) := by
  have he : C*(1+C⁻¹*D)=C+D := by rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hC,Matrix.one_mul]
  have h := abs_normSq_det_one_add_sub_one_le_of_trace_zero (C⁻¹*D) hT hx hF
  rw [← he,Matrix.det_mul,norm_mul,mul_pow,show ‖C.det‖^2*‖(1+C⁻¹*D).det‖^2-‖C.det‖^2 =
    ‖C.det‖^2*(‖(1+C⁻¹*D).det‖^2-1) by ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end NHBandPoisson
