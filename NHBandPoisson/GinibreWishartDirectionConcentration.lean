module

public import NHBandPoisson.GinibreWishartQuadraticLaw

/-! Exponential radial concentration in any finite family of unit directions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem measureReal_ginibreWishart_quadratic_far (r : ℕ) (v : Fin k → ℂ)
    (hv : directionLengthSq v = 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (ginibreScaledWishartLaw (r+1) (r+1) k).real
      {R : M | ε ≤ |ginibreWishartQuadraticValue v R - 1|} ≤
      Real.exp (-((ε-Real.log (1+ε))*(r+1))) +
        Real.exp (-((-ε-Real.log (1-ε))*(r+1))) := by
  let w := (r+1:ℝ)
  let ν := ginibreScaledWishartLaw w (r+1) k
  let q := ginibreWishartQuadraticValue v
  let f (R : M) := w*q R
  have hw : 0 < w := by positivity
  let _ : IsProbabilityMeasure ν := by
    unfold ν ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul w⁻¹).measurable.aemeasurable)).mpr inferInstance
  have hf : Measurable f := ((continuous_ginibreWishartQuadraticValue v).const_mul w).measurable
  have hLaw : ν.map f = gammaMeasure (r+1) 1 := map_ginibreScaledWishartLaw_quadratic r w hw v hv
  let upper : Set M := {R : M | 1+ε ≤ q R}
  let lower : Set M := {R : M | q R ≤ 1-ε}
  have hUp : ν.real upper = (gammaMeasure (r+1) 1).real (Ici (w*(1+ε))) := by
    rw [← hLaw,map_measureReal_apply hf measurableSet_Ici]
    apply congrArg ν.real
    ext R
    change 1+ε ≤ q R ↔ w*(1+ε) ≤ w*q R
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hw.le,
      fun h ↦ le_of_not_gt fun h' ↦ (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' hw)⟩
  have hDown : ν.real lower = (gammaMeasure (r+1) 1).real (Iic (w*(1-ε))) := by
    rw [← hLaw,map_measureReal_apply hf measurableSet_Iic]
    apply congrArg ν.real
    ext R
    change q R ≤ 1-ε ↔ w*q R ≤ w*(1-ε)
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hw.le,
      fun h ↦ le_of_not_gt fun h' ↦ (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' hw)⟩
  have hSub : {R : M | ε ≤ |q R-1|} ⊆ upper ∪ lower := by
    intro R hR
    change ε ≤ |q R-1| at hR
    by_cases hq : 0 ≤ q R-1
    · left
      change 1+ε ≤ q R
      rw [abs_of_nonneg hq] at hR
      linarith
    · right
      change q R ≤ 1-ε
      rw [abs_of_neg (lt_of_not_ge hq)] at hR
      linarith
  calc
    _ ≤ ν.real (upper ∪ lower) := measureReal_mono hSub
    _ ≤ ν.real upper + ν.real lower := measureReal_union_le _ _
    _ ≤ _ := by
      rw [hUp,hDown]
      have h₁ := measureReal_gammaLength_upperDeviation (r+1) (Nat.succ_pos r) ε hε
      have h₂ := measureReal_gammaLength_lowerDeviation (r+1) (Nat.succ_pos r) ε hε hε₁
      exact add_le_add (by simpa only [Nat.cast_add,Nat.cast_one,w] using h₁)
        (by simpa only [Nat.cast_add,Nat.cast_one,w] using h₂)

theorem measureReal_ginibreWishart_finite_directions_far
    {I : Type*} [Fintype I] (r : ℕ) (v : I → Fin k → ℂ) (hv : ∀ a, directionLengthSq (v a) = 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (ginibreScaledWishartLaw (r+1) (r+1) k).real
      {R : M | ∃ a, ε ≤ |ginibreWishartQuadraticValue (v a) R - 1|} ≤
      (Fintype.card I : ℝ)*(
        Real.exp (-((ε-Real.log (1+ε))*(r+1))) +
          Real.exp (-((-ε-Real.log (1-ε))*(r+1)))) := by
  let ν := ginibreScaledWishartLaw (r+1) (r+1) k
  let A (i : I) : Set M := {R : M | ε ≤ |ginibreWishartQuadraticValue (v i) R-1|}
  have hSet : {R : M | ∃ i, ε ≤ |ginibreWishartQuadraticValue (v i) R-1|} = ⋃ i, A i := by
    ext R
    simp [A]
  rw [hSet]
  change ν.real (⋃ i, A i) ≤ _
  calc
    _ ≤ ∑ i, ν.real (A i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, (
      Real.exp (-((ε-Real.log (1+ε))*(r+1))) + Real.exp (-((-ε-Real.log (1-ε))*(r+1)))) := by
      exact Finset.sum_le_sum fun i _ ↦ measureReal_ginibreWishart_quadratic_far r (v i) (hv i) hε hε₁
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end NHBandPoisson
