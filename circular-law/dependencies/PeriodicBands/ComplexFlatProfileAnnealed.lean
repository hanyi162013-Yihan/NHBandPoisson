module

public import PeriodicBands.ComplexProfileShift
public import PeriodicBands.ComplexFlatEntryMoments
public import PeriodicBands.ComplexProfileAnnealedArea
public import PeriodicBands.ComplexAnnealedAbsoluteGap

/-! # The flat-array annealed center agrees exactly with the row-array center -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def complexFlatProfileAnnealedLogDet {M : ℕ} (laws : Fin M × Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) : ℝ :=
  (1 / 2) * Real.log (∫ x, ‖(complexVarianceProfileMatrix S 0 x - z • 1).det‖ ^ 2
    ∂complexFlatEntryMeasure laws)

theorem complex_flat_profile_annealed_eq {M : ℕ} (laws : Fin M × Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) :
    complexFlatProfileAnnealedLogDet laws S z =
      complexProfileAnnealedLogDet (fun i j => laws (i, j)) S z := by
  let f := fun x : Fin M × Fin M → ℂ => ‖(complexVarianceProfileMatrix S 0 x - z • 1).det‖ ^ 2
  have hf : Measurable f := by unfold f complexVarianceProfileMatrix; fun_prop
  have hMP := independent_rows_uncurry_measurePreserving (fun p => (laws p).law)
  have hEq := integral_comp_measurePreserving hMP hf.aestronglyMeasurable
  have hPoint (x : Fin M → Fin M → ℂ) : f (Function.uncurry x) = ‖(randomMatrix S x - z • 1).det‖ ^ 2 := by
    dsimp only [f]
    rw [complex_profile_flat_eq_random, Function.curry_uncurry]
  simp only [hPoint] at hEq
  unfold complexFlatProfileAnnealedLogDet complexProfileAnnealedLogDet
  exact congrArg (fun t : ℝ => (1 / 2) * Real.log t) hEq.symm

theorem complex_flat_profile_annealed_law_invariant {M : ℕ}
    (L G : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) :
    complexFlatProfileAnnealedLogDet L S z = complexFlatProfileAnnealedLogDet G S z := by
  rw [complex_flat_profile_annealed_eq, complex_flat_profile_annealed_eq,
    complex_profile_annealed_eq_real_reference, complex_profile_annealed_eq_real_reference]

theorem complex_flat_profile_annealed_integrableOn {M : ℕ}
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) (s : Set ℂ) {R : ℝ} (hBound : ∀ z ∈ s, ‖z‖ ≤ R) :
    IntegrableOn (complexFlatProfileAnnealedLogDet laws S) s := by
  have hEq := funext (complex_flat_profile_annealed_eq laws S)
  rw [hEq]
  exact complex_profile_annealed_log_det_integrableOn (fun i j => laws (i, j)) S hDiag s hBound

theorem complex_flat_profile_annealed_absolute_gap {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hDiag : ∀ i, 0 < S i i)
    {V : ℝ} (hRows : ∀ i, ∑ j, S i j ≤ V)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hBound : ∀ z ∈ s, ‖z‖ ≤ R) :
    let μ := (complexFlatEntryMeasure laws).prod (volume.restrict s)
    let H := fun q : (Fin M × Fin M → ℂ) × ℂ => complexFlatProfileAnnealedLogDet laws S q.2 / M -
      normalizedLogDet (complexVarianceProfileMatrix S 0 q.1) q.2
    Integrable (fun q => |H q|) μ ∧ (∫ q, |H q| ∂μ) ≤ (∫ q, H q ∂μ) + volume.real s / M := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hRow := complex_profile_annealed_absolute_gap_bound hM (fun i j => laws (i, j)) S hS hDiag hRows s hs hz2 hBound
  have hMP := (independent_rows_curry_measurePreserving (fun p => (laws p).law)).prod
    (MeasurePreserving.id ((volume : Measure ℂ).restrict s))
  have hMean := integral_comp_measurePreserving hMP hRow.1.aestronglyMeasurable
  have hAnn : Measurable (complexProfileAnnealedLogDet (fun i j => laws (i, j)) S) :=
    (complex_profile_annealed_log_det_continuous _ S hDiag).measurable
  have hXm : Measurable (randomMatrix S) := by unfold randomMatrix; fun_prop
  have hDiff : Measurable (fun q : (Fin M → Fin M → ℂ) × ℂ =>
      complexProfileAnnealedLogDet (fun i j => laws (i, j)) S q.2 / M -
        normalizedLogDet (randomMatrix S q.1) q.2) :=
    ((hAnn.comp measurable_snd).div_const M).sub (normalizedLogDet_random_joint_measurable hXm)
  have hDifference := integral_comp_measurePreserving hMP hDiff.aestronglyMeasurable
  have hInt := hMP.integrable_comp_of_integrable hRow.1
  simp only [Function.comp_def, Prod.map, id_eq, ← complex_profile_flat_eq_random,
    ← complex_flat_profile_annealed_eq] at hInt hMean hDifference
  have hBound := hRow.2
  simp only [← complex_flat_profile_annealed_eq] at hBound
  exact ⟨hInt, hMean.le.trans (hBound.trans_eq
    (congrArg (fun t : ℝ => t + volume.real s / M) hDifference.symm))⟩

end PeriodicBands
