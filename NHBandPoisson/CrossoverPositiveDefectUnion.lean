module

public import NHBandPoisson.CrossoverPositiveDefectSectorIntegral
public import NHBandPoisson.CrossoverDefectSetSum

/-! Summing over nonempty defect sets uses their exact binomial count. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "J" => Fin (n+1)

theorem measurableSet_crossoverPositiveDefectSector (r : ℝ) (D : Finset J) :
    MeasurableSet {y : X | crossoverPositiveDefectSet r y = D} := by
  let B (i : J) := {y : X | r < ‖ginibreFrameCloseCoordinates y i‖}
  have hB (i : J) : MeasurableSet (B i) := by
    exact measurableSet_lt measurable_const (continuous_norm.measurable.comp
      ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates))
  have he : {y : X | crossoverPositiveDefectSet r y = D} =
      ⋂ i : J, if i ∈ D then B i else (B i)ᶜ := by
    ext y
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff,crossoverPositiveDefectSet,
      Finset.mem_filter,Finset.mem_univ,true_and]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ D <;> simp [B,hi]
  rw [he]
  exact MeasurableSet.iInter fun i ↦ by split_ifs; exact hB i; exact (hB i).compl

theorem lintegral_crossoverPositiveDefectUnion_le (r : ℝ) (f : X → ℝ≥0∞) (hf : Measurable f)
    {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (Z : ℝ≥0∞)
    (hSector : ∀ D : Finset J, (∫⁻ y, ({y : X | crossoverPositiveDefectSet r y = D}).indicator f y) ≤
      ENNReal.ofReal (a*s^D.card)*Z) :
    (∫⁻ y in {y : X | crossoverPositiveDefectSet r y ≠ ∅}, f y) ≤
      ENNReal.ofReal (a*crossoverDefectSetSum (n+1) s)*Z := by
  let Γ := (Finset.univ : Finset J).powerset.erase ∅
  let S (D : Finset J) := {y : X | crossoverPositiveDefectSet r y = D}
  let A := {y : X | crossoverPositiveDefectSet r y ≠ ∅}
  have hA : MeasurableSet A := (measurableSet_crossoverPositiveDefectSector r ∅).compl
  let F (D : Finset J) := (S D).indicator f
  have hF (D : Finset J) : Measurable (F D) :=
    hf.indicator (measurableSet_crossoverPositiveDefectSector r D)
  have hEq (y : X) : A.indicator f y = ∑ D ∈ Γ, F D y := by
    let D₀ := crossoverPositiveDefectSet r y
    by_cases h₀ : D₀ = ∅
    · have h : y ∉ A := by exact not_not.mpr h₀
      rw [indicator_of_notMem h]
      symm
      apply Finset.sum_eq_zero
      intro D hD
      have hp : D ≠ ∅ := (Finset.mem_erase.mp hD).1
      exact indicator_of_notMem (show y ∉ S D from fun h ↦ hp (h.symm.trans h₀)) f
    · have h : y ∈ A := h₀
      have hD₀ : D₀ ∈ Γ := Finset.mem_erase.mpr ⟨h₀,Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      rw [indicator_of_mem h,Finset.sum_eq_single D₀]
      · exact (indicator_of_mem (show y ∈ S D₀ from rfl) f).symm
      · intro D hD hh
        exact indicator_of_notMem (show y ∉ S D from fun h ↦ hh h.symm) f
      · intro hh
        exact (hh hD₀).elim
  change (∫⁻ y in A, f y) ≤ _
  rw [← lintegral_indicator hA]
  simp_rw [hEq]
  rw [lintegral_finsetSum Γ (fun D _ ↦ hF D)]
  refine (Finset.sum_le_sum (fun D _ ↦ hSector D)).trans_eq ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg ha (pow_nonneg hs _)),
    ← Finset.mul_sum]
  rfl

end NHBandPoisson
