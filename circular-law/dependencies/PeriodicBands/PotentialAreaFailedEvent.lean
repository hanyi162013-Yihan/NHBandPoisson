module

public import EllipticLaw.Appendix.RandomPotentialLocalL2
public import PeriodicBands.LogCutoffFailureBudget
public import PeriodicBands.ProbabilityAreaAEBudgets

/-! # Actual coupled logarithmic potentials pay only a square-root failed-area cost -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def potentialAreaSquareBudget (s : Set ℂ) (V : ℝ) : ℝ :=
  2 * Real.pi + 2 * (∫ z in s, ‖z‖ ^ 2) + 2 * V * volume.real s

theorem random_potential_area_square_budget {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hF : Integrable (fun q => matrixFrobeniusSq (X q)) μ)
    {V : ℝ} (hMean : (∫ q, matrixFrobeniusSq (X q) ∂μ) ≤ V * Fintype.card ι)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Integrable (fun q : Ω × ℂ => normalizedLogDet (X q.1) q.2 ^ 2) (μ.prod (volume.restrict s)) ∧
      (∫ q : Ω × ℂ, normalizedLogDet (X q.1) q.2 ^ 2 ∂μ.prod (volume.restrict s)) ≤ potentialAreaSquareBudget s V := by
  have h := random_normalizedLogDet_local_square_bound μ X hX hF s hs hz2
  have hCard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hEnergy : 2 * (∫ q, matrixFrobeniusSq (X q) ∂μ) / Fintype.card ι ≤ 2 * V := by
    apply (div_le_iff₀ hCard).mpr
    nlinarith
  have hScale := mul_le_mul_of_nonneg_left hEnergy (measureReal_nonneg (μ := volume) (s := s))
  refine ⟨h.1, h.2.trans ?_⟩
  unfold potentialAreaSquareBudget
  nlinarith

theorem coupled_potential_area_failed_event {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Matrix ι ι ℂ)
    (hX : Measurable X) (hY : Measurable Y)
    (hFX : Integrable (fun q => matrixFrobeniusSq (X q)) μ)
    (hFY : Integrable (fun q => matrixFrobeniusSq (Y q)) μ)
    {V : ℝ} (hMeanX : (∫ q, matrixFrobeniusSq (X q) ∂μ) ≤ V * Fintype.card ι)
    (hMeanY : (∫ q, matrixFrobeniusSq (Y q) ∂μ) ≤ V * Fintype.card ι)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {E : Set (Ω × ℂ)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (hFiber : ∀ᵐ z ∂volume.restrict s, μ.real ((fun q => (q, z)) ⁻¹' E) ≤ p) :
    (∫ q : Ω × ℂ, E.indicator
      (fun q => |normalizedLogDet (X q.1) q.2 - normalizedLogDet (Y q.1) q.2|) q
      ∂μ.prod (volume.restrict s)) ≤ Real.sqrt (volume.real s * p * (4 * potentialAreaSquareBudget s V)) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let ν := μ.prod (volume.restrict s)
  let u := fun q : Ω × ℂ => normalizedLogDet (X q.1) q.2
  let v := fun q : Ω × ℂ => normalizedLogDet (Y q.1) q.2
  have hU := random_potential_area_square_budget μ X hX hFX hMeanX s hs hz2
  have hV := random_potential_area_square_budget μ Y hY hFY hMeanY s hs hz2
  have hMeas : Measurable (fun q => |u q - v q|) :=
    ((normalizedLogDet_random_joint_measurable hX).sub (normalizedLogDet_random_joint_measurable hY)).abs
  have hMajor : Integrable (fun q => 2 * u q ^ 2 + 2 * v q ^ 2) ν := (hU.1.const_mul 2).add (hV.1.const_mul 2)
  have hPoint (q : Ω × ℂ) : |u q - v q| ^ 2 ≤ 2 * u q ^ 2 + 2 * v q ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (u q + v q)]
  have hSquare : Integrable (fun q => |u q - v q| ^ 2) ν :=
    hMajor.mono_nonneg (hMeas.pow_const 2).aestronglyMeasurable
      (ae_of_all ν (fun q => sq_nonneg _)) (ae_of_all ν hPoint)
  have hBound : (∫ q, |u q - v q| ^ 2 ∂ν) ≤ 4 * potentialAreaSquareBudget s V := by
    have h := integral_mono hSquare hMajor hPoint
    rw [integral_add (hU.1.const_mul 2) (hV.1.const_mul 2), integral_const_mul, integral_const_mul] at h
    nlinarith [hU.2, hV.2]
  have hMass := probability_times_area_failed_event_ae μ (volume.restrict s) hE hp hFiber
  have hMass' : ν.real E ≤ volume.real s * p := by
    simpa only [ν, measureReal_def, Measure.restrict_apply_univ] using hMass
  have hInt := integrable_nonneg_of_integrable_square ν hMeas.aestronglyMeasurable (fun _ => abs_nonneg _) hSquare
  exact integral_failed_event_le_sqrt ν hInt (fun _ => abs_nonneg _) hSquare hE hMass' hBound

end PeriodicBands
