module

public import PeriodicBands.ComplexRandomPrincipalUpperLoss

/-! # The actual reverse area loss transfers to arbitrary couplings with the prescribed exterior/interior marginal -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_principal_upper_loss_readout_area {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m)
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (hB : Measurable B) (hC : Measurable C) (hE : Measurable E)
    (readout : Λ → Ω × (Fin w → Fin w → ℂ))
    (hReadout : MeasurePreserving readout μ (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))))
    (s : Set ℂ) (hs : volume s ≠ ∞) :
    let L := fun q : Λ × ℂ =>
      max 0 (normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (readout q.1).2)
        (B (readout q.1).1) (C (readout q.1).1) (E (readout q.1).1)) q.2 -
        complexPrincipalLogMeanCenter θ (B (readout q.1).1) (C (readout q.1).1) (E (readout q.1).1) q.2)
    Integrable L (μ.prod (volume.restrict s)) ∧
      (∫ q, L q ∂μ.prod (volume.restrict s)) ≤ volume.real s / (2 * (w + m : ℕ)) := by
  have hData := complex_random_principal_square_upper_loss_area ρ hw hm laws θ hell hU hθ B C E hB hC hE s hs
  have hLift := hReadout.prod (MeasurePreserving.id ((volume : Measure ℂ).restrict s))
  refine ⟨hLift.integrable_comp_of_integrable hData.1, ?_⟩
  have hEq := integral_comp_measurePreserving hLift hData.1.aestronglyMeasurable
  exact hEq.trans_le hData.2

end PeriodicBands
