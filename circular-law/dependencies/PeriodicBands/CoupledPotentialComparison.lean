module

public import PeriodicBands.CommonCenterComparison
public import PeriodicBands.PotentialAreaFailedEvent

/-! # Entropy-free comparison of actual coupled potentials around a common conditional center -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem coupled_potential_common_center_comparison {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Matrix ι ι ℂ)
    (hX : Measurable X) (hY : Measurable Y)
    (hFX : Integrable (fun q => matrixFrobeniusSq (X q)) μ)
    (hFY : Integrable (fun q => matrixFrobeniusSq (Y q)) μ)
    {V : ℝ} (hMeanX : (∫ q, matrixFrobeniusSq (X q) ∂μ) ≤ V * Fintype.card ι)
    (hMeanY : (∫ q, matrixFrobeniusSq (Y q) ∂μ) ≤ V * Fintype.card ι)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    (H a : Ω × ℂ → ℝ) (ha : Integrable a (μ.prod (volume.restrict s))) (ha0 : ∀ q, 0 ≤ a q)
    (hRx : Integrable (fun q => max 0 (normalizedLogDet (X q.1) q.2 - H q)) (μ.prod (volume.restrict s)))
    (hRy : Integrable (fun q => max 0 (normalizedLogDet (Y q.1) q.2 - H q)) (μ.prod (volume.restrict s)))
    {E : Set (Ω × ℂ)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (hFiber : ∀ᵐ z ∂volume.restrict s, μ.real ((fun q => (q, z)) ⁻¹' E) ≤ p)
    (hGood : ∀ᵐ q ∂μ.prod (volume.restrict s), q ∉ E →
      H q - a q ≤ normalizedLogDet (X q.1) q.2 ∧ H q - a q ≤ normalizedLogDet (Y q.1) q.2) :
    (∫ q : Ω × ℂ, |normalizedLogDet (X q.1) q.2 - normalizedLogDet (Y q.1) q.2|
      ∂μ.prod (volume.restrict s)) ≤ (∫ q, a q ∂μ.prod (volume.restrict s)) +
      (∫ q, max 0 (normalizedLogDet (X q.1) q.2 - H q) ∂μ.prod (volume.restrict s)) +
      (∫ q, max 0 (normalizedLogDet (Y q.1) q.2 - H q) ∂μ.prod (volume.restrict s)) +
      Real.sqrt (volume.real s * p * (4 * potentialAreaSquareBudget s V)) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let ν := μ.prod (volume.restrict s)
  let u := fun q : Ω × ℂ => normalizedLogDet (X q.1) q.2
  let v := fun q : Ω × ℂ => normalizedLogDet (Y q.1) q.2
  have hU := random_potential_area_square_budget μ X hX hFX hMeanX s hs hz2
  have hV := random_potential_area_square_budget μ Y hY hFY hMeanY s hs hz2
  have huInt : Integrable u ν :=
    ((memLp_two_iff_integrable_sq (normalizedLogDet_random_joint_measurable hX).aestronglyMeasurable).mpr hU.1).integrable (by norm_num)
  have hvInt : Integrable v ν :=
    ((memLp_two_iff_integrable_sq (normalizedLogDet_random_joint_measurable hY).aestronglyMeasurable).mpr hV.1).integrable (by norm_num)
  have hRaw := common_center_integral_comparison ν u v H a huInt hvInt ha hRx hRy ha0 hE hGood
  have hBad := coupled_potential_area_failed_event μ X Y hX hY hFX hFY hMeanX hMeanY s hs hz2 hE hp hFiber
  dsimp only [ν, u, v] at hRaw
  linarith

end PeriodicBands
