module

public import PeriodicBands.PrincipalUpperLossReadout
public import PeriodicBands.LogMeanDeficitUniformOutside

/-! # Actual principal-square failure events, product-marginal probabilities and full-potential success bounds -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def principalSquareMeanDeficitEvent {Λ : Type*} {w m : ℕ}
    (θ : Fin w → Fin w → ℝ) (x : Λ → Fin w → Fin w → ℝ)
    (B : Λ → Matrix (Fin w) (Fin m) ℂ) (C : Λ → Matrix (Fin m) (Fin w) ℂ)
    (E : Λ → Matrix (Fin m) (Fin m) ℂ) (k ε : ℝ) : Set (Λ × ℂ) :=
  {q | ¬IsUnit (originalRectangularNoise θ (x q.1) + principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2) ∨
    k + ε * graphLogVolume (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2) <
      denseSquareLogMean θ (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2) -
        Real.log ‖(originalRectangularNoise θ (x q.1) + principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2).det‖}

theorem principal_square_deficit_event_measurable {Λ : Type*} [MeasurableSpace Λ] {w m : ℕ}
    (hw : 0 < w) (hm : 0 < m) (θ : Fin w → Fin w → ℝ) (x : Λ → Fin w → Fin w → ℝ)
    (B : Λ → Matrix (Fin w) (Fin m) ℂ) (C : Λ → Matrix (Fin m) (Fin w) ℂ)
    (E : Λ → Matrix (Fin m) (Fin m) ℂ) (hx : Measurable x)
    (hB : Measurable B) (hC : Measurable C) (hE : Measurable E) (k ε : ℝ) :
    MeasurableSet (principalSquareMeanDeficitEvent θ x B C E k ε) := by
  let D := fun q : Λ × ℂ => principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2
  have hD : Measurable D := principal_schur_deformation_composition_measurable hw hm
    (fun q : Λ × ℂ => B q.1) (fun q => C q.1) (fun q => E q.1) Prod.snd
    (hB.comp measurable_fst) (hC.comp measurable_fst) (hE.comp measurable_fst) measurable_snd
  have hSet := original_square_mean_deficit_measurableSet θ D hD k ε
  have hRead : Measurable (fun q : Λ × ℂ => (q, x q.1)) := measurable_id.prodMk (hx.comp measurable_fst)
  exact hRead hSet

theorem principal_square_deficit_event_success {Λ : Type*} {w m : ℕ}
    (θ : Fin w → Fin w → ℝ) (x : Λ → Fin w → Fin w → ℝ)
    (B : Λ → Matrix (Fin w) (Fin m) ℂ) (C : Λ → Matrix (Fin m) (Fin w) ℂ)
    (E : Λ → Matrix (Fin m) (Fin m) ℂ) (k ε : ℝ) (q : Λ × ℂ)
    (hExt : IsUnit (E q.1 - Matrix.scalar (Fin m) q.2))
    (hGood : q ∉ principalSquareMeanDeficitEvent θ x B C E k ε) :
    principalLogMeanCenter θ (B q.1) (C q.1) (E q.1) q.2 -
      (k + ε * graphLogVolume (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2)) / (w + m : ℕ) ≤
      normalizedLogDet (Matrix.fromBlocks (originalRectangularNoise θ (x q.1)) (B q.1) (C q.1) (E q.1)) q.2 := by
  simp only [principalSquareMeanDeficitEvent, Set.mem_setOf_eq, not_or, not_not, not_lt] at hGood
  have hZ := ((Matrix.isUnit_iff_isUnit_det _).mp hGood.1).ne_zero
  have h := principal_log_mean_center_success θ (originalRectangularNoise θ (x q.1))
    (B q.1) (C q.1) (E q.1) q.2 hExt hZ hGood.2
  linarith

theorem random_shifted_matrix_isUnit_ae {ι Λ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Λ]
    (μ : Measure Λ) [SigmaFinite μ] (E : Λ → Matrix ι ι ℂ) (hE : Measurable E) (s : Set ℂ) :
    ∀ᵐ q : Λ × ℂ ∂μ.prod (volume.restrict s), IsUnit (E q.1 - Matrix.scalar ι q.2) := by
  filter_upwards [random_planar_characteristic_ne_zero_finite μ E hE s] with q hq
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  apply norm_ne_zero_iff.mp
  rw [norm_det_matrix_minus_shift]
  exact norm_ne_zero_iff.mpr hq

theorem principal_square_deficit_event_readout_bound {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m)
    (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (hB : Measurable B) (hC : Measurable C) (hE : Measurable E)
    (readout : Λ → Ω × (Fin w → Fin w → ℝ))
    (hReadout : MeasurePreserving readout μ (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))))
    (k ε p : ℝ)
    (hPoint : ∀ Q : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real
        {x | ¬IsUnit (originalRectangularNoise θ x + Q) ∨
          k + ε * graphLogVolume Q < denseSquareLogMean θ Q - Real.log ‖(originalRectangularNoise θ x + Q).det‖} ≤ p)
    (z : ℂ) :
    μ.real {q | (q, z) ∈ principalSquareMeanDeficitEvent θ (fun q => (readout q).2)
      (fun q => B (readout q).1) (fun q => C (readout q).1) (fun q => E (readout q).1) k ε} ≤ p := by
  let D := fun q => principalSchurDeformation (B q) (C q) (E q) z
  have hD : Measurable D := principal_schur_deformation_composition_measurable hw hm B C E (fun _ => z)
    hB hC hE measurable_const
  let A := {q : Ω × (Fin w → Fin w → ℝ) | ¬IsUnit (originalRectangularNoise θ q.2 + D q.1) ∨
    k + ε * graphLogVolume (D q.1) < denseSquareLogMean θ (D q.1) - Real.log ‖(originalRectangularNoise θ q.2 + D q.1).det‖}
  have hA : MeasurableSet A := original_square_mean_deficit_measurableSet θ D hD k ε
  have hBound := original_square_mean_deficit_product_bound laws θ ρ D hD k ε p hPoint
  have hEq : μ.real (readout ⁻¹' A) =
      (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))).real A :=
    congrArg ENNReal.toReal (hReadout.measure_preimage hA.nullMeasurableSet)
  change μ.real (readout ⁻¹' A) ≤ p
  rw [hEq]
  exact hBound

end PeriodicBands
