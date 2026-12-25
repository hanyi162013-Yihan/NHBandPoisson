module

public import NHBandPoisson.CrossoverBulkPositiveCouplingCoordinateEnergy
public import NHBandPoisson.CrossoverBulkPositiveReferenceLaw

/-! The positive coordinate energy bound descends to the actual closed
frame law from its hierarchical reference coupling. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem exists_integrable_and_integral_crossoverBulkClosedFrameEnergy_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ B : ℝ,0≤B ∧ ∀ (l : ℕ),1≤l → ∀ {q W : ℝ},0≤q → q≤1-δ → 0<W →
      ∀ hK : (ginibreCyclicComplexRowCovariance l q W).PosDef,
      let μ := ginibreFrameHierarchicalLaw l q W hK (k+1)
      let H (z : Fin l→X) := ∑ i,‖ginibreFrameCloseCoordinates z i‖^2
      Integrable H μ ∧ (∫ z,H z ∂μ)≤B*((l+1:ℕ):ℝ)/W := by
  obtain ⟨A,B,hA,hB,h⟩ := exists_crossoverBulkPositiveCoupling_coordinateEnergy (k:=k) hδ hδ₁
  refine ⟨B,hB,?_⟩
  intro l hl q W hq hBulk hW hK μ H
  let ρ := crossoverHierarchicalFrameCoupling l q W (k+1)
  have hF : Measurable H := Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).norm).pow_const 2
  have hMap : ρ.map Prod.fst=μ := map_fst_crossoverHierarchicalFrameCoupling l q W hK (k+1)
  have hρ : Integrable (fun z ↦ H z.1) ρ :=
    (h l hl hq hBulk hW).2.1
  have hI : Integrable H μ := by
    rw [← hMap]
    exact (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).mpr hρ
  refine ⟨hI,?_⟩
  rw [← hMap,integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable]
  have hBound := (h l hl hq hBulk hW).2.2.2
  exact (le_add_of_nonneg_right (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hBound

end NHBandPoisson
