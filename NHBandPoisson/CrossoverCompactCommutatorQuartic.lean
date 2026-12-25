module

public import NHBandPoisson.CrossoverCompactStandardizedQuartic
public import NHBandPoisson.CrossoverCompactQuadraticEnergy

/-! The heat quadratic's commutator correction is a quartic score
of adjacent increments in standardized Frobenius coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

theorem abs_ginibreHilbertSchmidtSq_sub_le (X Y : M) :
    |ginibreHilbertSchmidtSq X-ginibreHilbertSchmidtSq Y|≤
      (k:ℝ)^2*(‖X‖+‖Y‖)*‖X-Y‖ := by
  have hSite (i j : Fin k) : |‖X i j‖^2-‖Y i j‖^2|≤(‖X‖+‖Y‖)*‖X-Y‖ := by
    have hDiff := (abs_norm_sub_norm_le (X i j) (Y i j)).trans
      (show ‖X i j-Y i j‖≤‖X-Y‖ from norm_entry_le_ginibreMatrixOperatorNorm (X-Y) i j)
    have hSum : ‖X i j‖+‖Y i j‖≤‖X‖+‖Y‖ :=
      add_le_add (norm_entry_le_ginibreMatrixOperatorNorm X i j) (norm_entry_le_ginibreMatrixOperatorNorm Y i j)
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0≤‖X i j‖+‖Y i j‖)]
    exact mul_le_mul hSum hDiff (abs_nonneg _) (by positivity)
  simp only [ginibreHilbertSchmidtSq_eq_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k,∑ _j : Fin k,(‖X‖+‖Y‖)*‖X-Y‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hSite i j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem abs_ginibreHilbertSchmidtSq_commutator_sub_le (hk : 0<k)
    (X Y U V₀ : M) {r h : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hU : ‖U‖≤r) (hV : ‖V₀‖≤r)
    (hXU : ‖X-U‖≤h) (hYV : ‖Y-V₀‖≤h) :
    |ginibreHilbertSchmidtSq (X*Y-Y*X)-ginibreHilbertSchmidtSq (U*V₀-V₀*U)|≤
      16*(k:ℝ)^2*r^3*h := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hr : 0≤r := (norm_nonneg X).trans hX
  have hh : 0≤h := (norm_nonneg (X-U)).trans hXU
  have hMul (A B : M) (ha : ‖A‖≤r) (hb : ‖B‖≤r) : ‖A*B-B*A‖≤2*r^2 :=
    (norm_sub_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hr))
      ((norm_mul_le _ _).trans (mul_le_mul hb ha (norm_nonneg _) hr))).trans_eq (by ring))
  have hDiff : ‖(X*Y-Y*X)-(U*V₀-V₀*U)‖≤4*r*h := by
    have hEq : (X*Y-Y*X)-(U*V₀-V₀*U)=(X-U)*Y+U*(Y-V₀)-((Y-V₀)*X+V₀*(X-U)) := by
      noncomm_ring
    have h₁ : ‖(X-U)*Y‖≤h*r := (norm_mul_le _ _).trans (mul_le_mul hXU hY (norm_nonneg _) hh)
    have h₂ : ‖U*(Y-V₀)‖≤r*h := (norm_mul_le _ _).trans (mul_le_mul hU hYV (norm_nonneg _) hr)
    have h₃ : ‖(Y-V₀)*X‖≤h*r := (norm_mul_le _ _).trans (mul_le_mul hYV hX (norm_nonneg _) hh)
    have h₄ : ‖V₀*(X-U)‖≤r*h := (norm_mul_le _ _).trans (mul_le_mul hV hXU (norm_nonneg _) hr)
    rw [hEq]
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      ((norm_add_le _ _).trans (add_le_add h₃ h₄))).trans_eq (by ring))
  refine (abs_ginibreHilbertSchmidtSq_sub_le _ _).trans ?_
  calc
    _ ≤ (k:ℝ)^2*(2*r^2+2*r^2)*(4*r*h) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hMul X Y hX hY) (hMul U V₀ hU hV)) (by positivity))
        hDiff (norm_nonneg _) (by positivity)
    _ = _ := by ring

def crossoverCompactStandardizedCommutator (x : V×V) : ℝ :=
  let P := crossoverCompactFrobeniusCoordinates k
  ginibreHilbertSchmidtSq (P x.1*P x.2-P x.2*P x.1)

theorem continuous_crossoverCompactStandardizedCommutator :
    Continuous (@crossoverCompactStandardizedCommutator k) := by
  unfold crossoverCompactStandardizedCommutator
  simp only [ginibreHilbertSchmidtSq_eq_sum]
  fun_prop

theorem ginibreHilbertSchmidtSq_commutator_real_smul (a b : ℝ) (X Y : M) :
    ginibreHilbertSchmidtSq ((a • X)*(b • Y)-(b • Y)*(a • X))=
      (a*b)^2*ginibreHilbertSchmidtSq (X*Y-Y*X) := by
  have h : (a • X)*(b • Y)-(b • Y)*(a • X)=(a*b) • (X*Y-Y*X) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm b a,smul_sub]
  rw [h,← Complex.coe_smul,ginibreHilbertSchmidtSq_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem crossoverCompactFilterCommutatorSq_eq (q : ℝ) (X Y : M) :
    crossoverCompactFilterCommutatorSq q X Y=
      (ginibreAngularIncrementWeight q*(1-ginibreAngularIncrementWeight q))^2*
        ginibreHilbertSchmidtSq (X*Y-Y*X) :=
  ginibreHilbertSchmidtSq_commutator_real_smul _ _ _ _

theorem exists_norm_crossoverCompactStandardizedCommutator_bounds (hk : 0<k) :
    ∃ D : ℝ,0≤D ∧
      (∀ x : V×V,‖crossoverCompactStandardizedCommutator x‖≤D*‖x‖^4) ∧
      (∀ x y : V×V,|crossoverCompactStandardizedCommutator x-crossoverCompactStandardizedCommutator y|≤
        D*(max ‖x‖ ‖y‖)^3*‖x-y‖) := by
  let P := crossoverCompactFrobeniusCoordinates k
  let K : ℝ := (k:ℝ)^2
  let D := 16*(k:ℝ)^2*K^4
  have hK : 0≤K := by dsimp only [K]; positivity
  have hD : 0≤D := by dsimp only [D]; positivity
  have hP (x : V) : ‖P x‖≤K*‖x‖ := norm_crossoverCompactFrobeniusCoordinates_le x
  have hDiff (x y : V×V) : |crossoverCompactStandardizedCommutator x-crossoverCompactStandardizedCommutator y|≤
      D*(max ‖x‖ ‖y‖)^3*‖x-y‖ := by
    let r := K*max ‖x‖ ‖y‖
    let h := K*‖x-y‖
    have h₁ : ‖P x.1‖≤r :=
      (hP _).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hK)
    have h₂ : ‖P x.2‖≤r :=
      (hP _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hK)
    have h₃ : ‖P y.1‖≤r :=
      (hP _).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hK)
    have h₄ : ‖P y.2‖≤r :=
      (hP _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hK)
    have h₅ : ‖P x.1-P y.1‖≤h := by
      rw [← map_sub]
      exact (hP _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)
    have h₆ : ‖P x.2-P y.2‖≤h := by
      rw [← map_sub]
      exact (hP _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)
    exact (abs_ginibreHilbertSchmidtSq_commutator_sub_le hk _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆).trans_eq
      (by dsimp only [r,h,D]; ring)
  refine ⟨D,hD,fun x ↦ ?_,hDiff⟩
  have hZero : crossoverCompactStandardizedCommutator (0:V×V)=0 := by
    simp [crossoverCompactStandardizedCommutator,ginibreHilbertSchmidtSq_eq_sum]
  have h := hDiff x 0
  rw [hZero,sub_zero,norm_zero,max_eq_left (norm_nonneg x),sub_zero,← Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end NHBandPoisson
