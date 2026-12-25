module

public import PeriodicBands.ComplexPrincipalUpperLossReadout
public import PeriodicBands.PrincipalMeanDeficitEvent
public import PeriodicBands.ComplexLogMeanDeficitUniformOutside

/-! # Actual principal-square failure events, product-marginal probabilities and full-potential success bounds -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def complexPrincipalSquareMeanDeficitEvent {Λ : Type*} {w m : ℕ}
    (θ : Fin w → Fin w → ℂ) (x : Λ → Fin w → Fin w → ℂ)
    (B : Λ → Matrix (Fin w) (Fin m) ℂ) (C : Λ → Matrix (Fin m) (Fin w) ℂ)
    (E : Λ → Matrix (Fin m) (Fin m) ℂ) (k ε : ℝ) : Set (Λ × ℂ) :=
  {q | ¬IsUnit (complexRectangularNoise θ (x q.1) + principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2) ∨
    k + ε * graphLogVolume (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2) <
      complexDenseSquareLogMean θ (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2) -
        Real.log ‖(complexRectangularNoise θ (x q.1) + principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2).det‖}

theorem complex_principal_square_deficit_event_measurable {Λ : Type*} [MeasurableSpace Λ] {w m : ℕ}
    (hw : 0 < w) (hm : 0 < m) (θ : Fin w → Fin w → ℂ) (x : Λ → Fin w → Fin w → ℂ)
    (B : Λ → Matrix (Fin w) (Fin m) ℂ) (C : Λ → Matrix (Fin m) (Fin w) ℂ)
    (E : Λ → Matrix (Fin m) (Fin m) ℂ) (hx : Measurable x)
    (hB : Measurable B) (hC : Measurable C) (hE : Measurable E) (k ε : ℝ) :
    MeasurableSet (complexPrincipalSquareMeanDeficitEvent θ x B C E k ε) := by
  let D := fun q : Λ × ℂ => principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2
  have hD : Measurable D := principal_schur_deformation_composition_measurable hw hm
    (fun q : Λ × ℂ => B q.1) (fun q => C q.1) (fun q => E q.1) Prod.snd
    (hB.comp measurable_fst) (hC.comp measurable_fst) (hE.comp measurable_fst) measurable_snd
  have hSet := complex_square_mean_deficit_measurableSet θ D hD k ε
  have hRead : Measurable (fun q : Λ × ℂ => (q, x q.1)) := measurable_id.prodMk (hx.comp measurable_fst)
  exact hRead hSet

theorem complex_principal_square_deficit_event_success {Λ : Type*} {w m : ℕ}
    (θ : Fin w → Fin w → ℂ) (x : Λ → Fin w → Fin w → ℂ)
    (B : Λ → Matrix (Fin w) (Fin m) ℂ) (C : Λ → Matrix (Fin m) (Fin w) ℂ)
    (E : Λ → Matrix (Fin m) (Fin m) ℂ) (k ε : ℝ) (q : Λ × ℂ)
    (hExt : IsUnit (E q.1 - Matrix.scalar (Fin m) q.2))
    (hGood : q ∉ complexPrincipalSquareMeanDeficitEvent θ x B C E k ε) :
    complexPrincipalLogMeanCenter θ (B q.1) (C q.1) (E q.1) q.2 -
      (k + ε * graphLogVolume (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2)) / (w + m : ℕ) ≤
      normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (x q.1)) (B q.1) (C q.1) (E q.1)) q.2 := by
  simp only [complexPrincipalSquareMeanDeficitEvent, Set.mem_setOf_eq, not_or, not_not, not_lt] at hGood
  have hZ := ((Matrix.isUnit_iff_isUnit_det _).mp hGood.1).ne_zero
  have h := complex_principal_log_mean_center_success θ (complexRectangularNoise θ (x q.1))
    (B q.1) (C q.1) (E q.1) q.2 hExt hZ hGood.2
  linarith

theorem complex_principal_square_deficit_event_readout_bound {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m)
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (hB : Measurable B) (hC : Measurable C) (hE : Measurable E)
    (readout : Λ → Ω × (Fin w → Fin w → ℂ))
    (hReadout : MeasurePreserving readout μ (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))))
    (k ε p : ℝ)
    (hPoint : ∀ Q : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real
        {x | ¬IsUnit (complexRectangularNoise θ x + Q) ∨
          k + ε * graphLogVolume Q < complexDenseSquareLogMean θ Q - Real.log ‖(complexRectangularNoise θ x + Q).det‖} ≤ p)
    (z : ℂ) :
    μ.real {q | (q, z) ∈ complexPrincipalSquareMeanDeficitEvent θ (fun q => (readout q).2)
      (fun q => B (readout q).1) (fun q => C (readout q).1) (fun q => E (readout q).1) k ε} ≤ p := by
  let D := fun q => principalSchurDeformation (B q) (C q) (E q) z
  have hD : Measurable D := principal_schur_deformation_composition_measurable hw hm B C E (fun _ => z)
    hB hC hE measurable_const
  let A := {q : Ω × (Fin w → Fin w → ℂ) | ¬IsUnit (complexRectangularNoise θ q.2 + D q.1) ∨
    k + ε * graphLogVolume (D q.1) < complexDenseSquareLogMean θ (D q.1) - Real.log ‖(complexRectangularNoise θ q.2 + D q.1).det‖}
  have hA : MeasurableSet A := complex_square_mean_deficit_measurableSet θ D hD k ε
  have hBound := complex_square_mean_deficit_product_bound laws θ ρ D hD k ε p hPoint
  have hEq : μ.real (readout ⁻¹' A) =
      (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))).real A :=
    congrArg ENNReal.toReal (hReadout.measure_preimage hA.nullMeasurableSet)
  change μ.real (readout ⁻¹' A) ≤ p
  rw [hEq]
  exact hBound

end PeriodicBands
