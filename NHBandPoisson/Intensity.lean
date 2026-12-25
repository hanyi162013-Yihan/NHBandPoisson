module

public import NHBandPoisson.Eigenlines
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The joint law of a uniformly marked eigenvalue and right eigenline in
Definition 2.1, before disintegration in the spectral parameter. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

abbrev EigenpairMark (W ℓ : ℕ) := ℂ × BandMatrix W ℓ

variable {W ℓ : ℕ}

theorem card_site (W ℓ : ℕ) : Fintype.card (Site W ℓ) = W * ℓ := by
  simp [Site, Nat.mul_comm]

noncomputable def indexedRightEigenpair (j : Fin (Fintype.card (Site W ℓ))) (A : BandMatrix W ℓ) :
    EigenpairMark W ℓ :=
  (orderedEigenvalues A j, orderedRightLine A j)

theorem measurable_indexedRightEigenpair (j : Fin (Fintype.card (Site W ℓ))) :
    Measurable (indexedRightEigenpair j) :=
  (measurable_orderedEigenvalues.eval (a := j)).prodMk (measurable_orderedRightLine j)

/-- The expected counting measure of the marked eigenpairs. -/
noncomputable def rightEigenpairCountingMeasure (W ℓ : ℕ) : Measure (EigenpairMark W ℓ) :=
  ∑ j : Fin (Fintype.card (Site W ℓ)), (matrixLaw W ℓ).map (indexedRightEigenpair j)

/-- Divide the expected counting measure by the deterministic matrix size. -/
noncomputable def rightEigenpairIntensity (W ℓ : ℕ) : Measure (EigenpairMark W ℓ) :=
  ((W * ℓ : ℕ) : ℝ≥0∞)⁻¹ • rightEigenpairCountingMeasure W ℓ

theorem rightEigenpairCountingMeasure_univ :
    rightEigenpairCountingMeasure W ℓ Set.univ = ((W * ℓ : ℕ) : ℝ≥0∞) := by
  simp [rightEigenpairCountingMeasure, Measure.finsetSum_apply, mul_comm]

theorem isProbabilityMeasure_rightEigenpairIntensity (hW : 0 < W) (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (rightEigenpairIntensity W ℓ) := by
  constructor
  rw [rightEigenpairIntensity, Measure.smul_apply, smul_eq_mul,
    rightEigenpairCountingMeasure_univ]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.mul_pos hW hℓ).ne')
    (ENNReal.natCast_ne_top _)

theorem rightEigenpairCountingMeasure_eq (hW : 0 < W) (hℓ : 0 < ℓ)
    (s : Set (EigenpairMark W ℓ)) :
    rightEigenpairCountingMeasure W ℓ s =
      ((W * ℓ : ℕ) : ℝ≥0∞) * rightEigenpairIntensity W ℓ s := by
  rw [rightEigenpairIntensity, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.mul_pos hW hℓ).ne')
      (ENNReal.natCast_ne_top _), one_mul]

/-- Count every index whose marked eigenpair lies in the indicated set. -/
noncomputable def rightEigenpairCount (s : Set (EigenpairMark W ℓ)) (A : BandMatrix W ℓ) :
    ℝ≥0∞ :=
  ∑ j : Fin (Fintype.card (Site W ℓ)),
    s.indicator (fun _ ↦ 1) (indexedRightEigenpair j A)

theorem measurable_rightEigenpairCount {s : Set (EigenpairMark W ℓ)} (hs : MeasurableSet s) :
    Measurable (rightEigenpairCount s) := by
  unfold rightEigenpairCount
  exact Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_const.indicator hs).comp (measurable_indexedRightEigenpair j)

theorem lintegral_rightEigenpairCount {s : Set (EigenpairMark W ℓ)} (hs : MeasurableSet s) :
    ∫⁻ A, rightEigenpairCount s A ∂matrixLaw W ℓ = rightEigenpairCountingMeasure W ℓ s := by
  unfold rightEigenpairCount rightEigenpairCountingMeasure
  have hm (j : Fin (Fintype.card (Site W ℓ))) :
      Measurable (fun A : BandMatrix W ℓ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (indexedRightEigenpair j A)) :=
    (measurable_const.indicator hs).comp (measurable_indexedRightEigenpair j)
  rw [lintegral_finsetSum _ (fun j _ ↦ hm j), Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_indicator_const_comp (measurable_indexedRightEigenpair j) hs 1, one_mul,
    Measure.map_apply (measurable_indexedRightEigenpair j) hs]

theorem one_le_rightEigenpairCount {s : Set (EigenpairMark W ℓ)} {A : BandMatrix W ℓ}
    {j : Fin (Fintype.card (Site W ℓ))} (hj : indexedRightEigenpair j A ∈ s) :
    1 ≤ rightEigenpairCount s A := by
  have h := Finset.single_le_sum
    (f := fun j ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (indexedRightEigenpair j A))
    (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  simpa [hj, rightEigenpairCount] using h

end NHBandPoisson
