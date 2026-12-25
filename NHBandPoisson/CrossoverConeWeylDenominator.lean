module

public import NHBandPoisson.CrossoverCholeskyWeylDrift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Vandermonde

/-! The positive cone's exponential Weyl alternant is an eigenfunction
of the flat Laplacian on logarithmic eigenvalues. -/

@[expose] public noncomputable section

open Function Matrix
open scoped BigOperators

namespace NHBandPoisson

def crossoverConeWeylDenominator {k : ℕ} (x : Fin k→ℝ) : ℝ :=
  (Matrix.of fun i j : Fin k ↦ Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*x j)).det

theorem crossoverConeWeylDenominator_eq_vandermonde {k : ℕ} (x : Fin k→ℝ) :
    crossoverConeWeylDenominator x =
      Real.exp (-ginibreWeylFrequencyCenter k*(∑ i,x i))*(Matrix.vandermonde fun j ↦ Real.exp (x j)).det := by
  let A := (Matrix.vandermonde fun j ↦ Real.exp (x j))ᵀ
  let v (j : Fin k) := Real.exp (-ginibreWeylFrequencyCenter k*x j)
  have hE : (Matrix.of fun i j : Fin k ↦ Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*x j))=
      Matrix.of fun i j ↦ v j*A i j := by
    ext i j
    simp only [Matrix.of_apply,A,v,Matrix.transpose_apply,Matrix.vandermonde_apply,← Real.exp_nat_mul,
      ← Real.exp_add]
    congr 1
    ring
  unfold crossoverConeWeylDenominator
  rw [hE,Matrix.det_mul_row]
  simp only [v,A,← Real.exp_sum,← Finset.mul_sum,Matrix.det_transpose]

private theorem sum_crossoverConeWeylPairCenters {k : ℕ} (x : Fin k→ℝ) :
    (∑ i,∑ j ∈ Finset.Ioi i,(x i+x j)/2)=ginibreWeylFrequencyCenter k*(∑ i,x i) := by
  have hFirst (i : Fin k) : (∑ _ ∈ Finset.Ioi i,x i)=((k:ℝ)-1-i.val)*x i := by
    rw [Finset.sum_const,nsmul_eq_mul,Fin.card_Ioi,
      Nat.cast_sub (by have := i.isLt; omega : i.val≤k-1),
      Nat.cast_sub (by have := i.isLt; omega : 1≤k),Nat.cast_one]
  have hSecond : (∑ i : Fin k,∑ j ∈ Finset.Ioi i,x j)=∑ j,(j.val:ℝ)*x j := by
    have hi (i : Fin k) : (∑ j ∈ Finset.Ioi i,x j)=∑ j : Fin k,if i < j then x j else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    have hj (j : Fin k) : (∑ i : Fin k,if i < j then x j else 0)=(j.val:ℝ)*x j := by
      rw [← Finset.sum_filter,show Finset.univ.filter (fun i : Fin k ↦ i < j)=Finset.Iio j by
        ext i; simp,Finset.sum_const,nsmul_eq_mul,Fin.card_Iio]
    simp only [hi]
    rw [Finset.sum_comm]
    simp only [hj]
  simp only [← Finset.sum_div,Finset.sum_add_distrib,hFirst,hSecond]
  rw [← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ginibreWeylFrequencyCenter
  ring

theorem crossoverConeWeylDenominator_eq_sinh_prod {k : ℕ} (x : Fin k→ℝ) :
    crossoverConeWeylDenominator x=∏ i,∏ j ∈ Finset.Ioi i,2*Real.sinh ((x j-x i)/2) := by
  have h (a b : ℝ) : Real.exp b-Real.exp a=Real.exp ((a+b)/2)*(2*Real.sinh ((b-a)/2)) := by
    rw [Real.sinh_eq,show 2*((Real.exp ((b-a)/2)-Real.exp (-((b-a)/2)))/2)=
      Real.exp ((b-a)/2)-Real.exp (-((b-a)/2)) by ring,mul_sub,← Real.exp_add,← Real.exp_add]
    rw [show (a+b)/2+(b-a)/2=b by ring,show (a+b)/2+-((b-a)/2)=a by ring]
  rw [crossoverConeWeylDenominator_eq_vandermonde,Matrix.det_vandermonde]
  simp_rw [h,Finset.prod_mul_distrib,← Real.exp_sum]
  rw [sum_crossoverConeWeylPairCenters,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]

theorem crossoverConeWeylDenominator_pos {k : ℕ} {x : Fin k→ℝ} (hx : StrictMono x) :
    0<crossoverConeWeylDenominator x := by
  rw [crossoverConeWeylDenominator_eq_vandermonde,Matrix.det_vandermonde]
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_)
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (hx (Finset.mem_Ioi.mp hj)))

private theorem hasDerivAt_crossoverExpLinearCoordinate {k : ℕ}
    (a x : Fin k→ℝ) (i : Fin k) (y : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (∑ j,a j*update x i z j))
      (a i*Real.exp (∑ j,a j*update x i y j)) y := by
  have h (j : Fin k) : HasDerivAt (fun z ↦ a j*update x i z j)
      (if j=i then a j else 0) y := by
    by_cases hji : j=i
    · subst j
      simpa only [update_self,ite_true,mul_one,id_eq] using (hasDerivAt_id y).const_mul (a i)
    · simpa only [update_of_ne hji,ite_eq_right hji] using hasDerivAt_const y (a j*x j)
  have hSum := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ ↦ h j)
  have hS : (∑ j : Fin k,if j=i then a j else 0)=a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  rw [hS] at hSum
  simpa only [mul_comm (a i)] using hSum.exp

private theorem crossoverConeWeylDenominator_eq_exp_sum {k : ℕ} (x : Fin k→ℝ) :
    crossoverConeWeylDenominator x =
      ∑ σ : Equiv.Perm (Fin k),(↑(Equiv.Perm.sign σ):ℤ) *
        Real.exp (∑ j,(((σ j).val:ℝ)-ginibreWeylFrequencyCenter k)*x j) := by
  unfold crossoverConeWeylDenominator
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply,← Real.exp_sum]

set_option maxHeartbeats 6800000 in
theorem crossoverConeWeylDenominator_coordinate_secondDerivative {k : ℕ} (x : Fin k→ℝ) (i : Fin k) :
    deriv (deriv fun y : ℝ ↦ crossoverConeWeylDenominator (update x i y)) (x i) =
      ∑ σ : Equiv.Perm (Fin k),(↑(Equiv.Perm.sign σ):ℤ) *
        (((σ i).val:ℝ)-ginibreWeylFrequencyCenter k)^2 *
          Real.exp (∑ j,(((σ j).val:ℝ)-ginibreWeylFrequencyCenter k)*x j) := by
  let a (σ : Equiv.Perm (Fin k)) (j : Fin k) := ((σ j).val:ℝ)-ginibreWeylFrequencyCenter k
  let c (σ : Equiv.Perm (Fin k)) : ℝ := (↑(Equiv.Perm.sign σ):ℤ)
  let F (σ : Equiv.Perm (Fin k)) (y : ℝ) := Real.exp (∑ j,a σ j*update x i y j)
  have hD₁ (y : ℝ) : deriv (fun y : ℝ ↦ crossoverConeWeylDenominator (update x i y)) y =
      ∑ σ,c σ*(a σ i*F σ y) := by
    simp_rw [crossoverConeWeylDenominator_eq_exp_sum]
    exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun σ _ ↦
      (hasDerivAt_crossoverExpLinearCoordinate (a σ) x i y).const_mul (c σ))).deriv
  rw [funext hD₁]
  have hD₂ := (HasDerivAt.fun_sum (u:=Finset.univ) (fun σ _ ↦
    ((hasDerivAt_crossoverExpLinearCoordinate (a σ) x i (x i)).const_mul (a σ i)).const_mul (c σ))).deriv
  change deriv (fun y ↦ ∑ σ,c σ*(a σ i*F σ y)) (x i)=_ at hD₂
  rw [hD₂]
  apply Finset.sum_congr rfl
  intro σ _
  change c σ*(a σ i*(a σ i*F σ (x i)))=c σ*(a σ i)^2*Real.exp (∑ j,a σ j*x j)
  unfold F
  rw [Function.update_eq_self]
  ring

theorem crossoverConeWeylDenominator_laplacian {k : ℕ} (x : Fin k→ℝ) :
    (∑ i,deriv (deriv fun y : ℝ ↦ crossoverConeWeylDenominator (update x i y)) (x i)) =
      ginibreWeylZeroEnergy k*crossoverConeWeylDenominator x := by
  simp_rw [crossoverConeWeylDenominator_coordinate_secondDerivative]
  rw [Finset.sum_comm,crossoverConeWeylDenominator_eq_exp_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let v := Real.exp (∑ j,(((σ j).val:ℝ)-ginibreWeylFrequencyCenter k)*x j)
  let c : ℝ := (↑(Equiv.Perm.sign σ):ℤ)
  change (∑ i,c*(((σ i).val:ℝ)-ginibreWeylFrequencyCenter k)^2*v)=_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have h : (∑ i,(((σ i).val:ℝ)-ginibreWeylFrequencyCenter k)^2)=ginibreWeylZeroEnergy k :=
    Equiv.sum_comp σ (fun i : Fin k ↦ ((i.val:ℝ)-ginibreWeylFrequencyCenter k)^2)
  rw [h]
  change c*ginibreWeylZeroEnergy k*v=ginibreWeylZeroEnergy k*(c*v)
  ring

end NHBandPoisson
