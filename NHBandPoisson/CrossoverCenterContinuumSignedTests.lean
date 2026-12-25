module

public import NHBandPoisson.CrossoverCenterContinuumNormTests

/-! Signed clipped continuum integrals and their iterated form. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "Ω[" k "]" => (G[k]×I[k])×(P[k]×X[k])

theorem integral_prod_crossoverCenterContinuumSignedClip {k : ℕ}
    (τ : ℝ) (d : F[k]→ℂ) (α : Measure (G[k]×I[k])) (B : Measure P[k]) (Q : Measure X[k])
    [IsFiniteMeasure α] [IsFiniteMeasure B] [IsFiniteMeasure Q]
    (hLoop : ∀ᵐ v ∂B,v∈crossoverSourceCompactBasedLoopSet (k+1)) {r : ℝ} (hr : 0<r) :
    (∫ a,∫ v,crossoverSourceCompactWindingSignTest (k+1) (k+1) v.1 *
      (crossoverCenterContinuumSourceAt d (a,v) *
        crossoverComplexClip r hr (crossoverCenterContinuumBorderAt τ d (a,v))) ∂B.prod Q ∂α) =
      ∫ z,crossoverCenterContinuumWindingSource d z *
        crossoverComplexClip r hr (crossoverCenterContinuumBorderAt τ d z) ∂α.prod (B.prod Q) := by
  let μ := α.prod (B.prod Q)
  let g (z : Ω[k]) := crossoverCenterContinuumWindingSource d z *
    crossoverComplexClip r hr (crossoverCenterContinuumBorderAt τ d z)
  have h₁ : QuasiMeasurePreserving (Prod.fst : P[k]×X[k]→P[k]) (B.prod Q) B :=
    Measure.quasiMeasurePreserving_fst
  have h₂ : QuasiMeasurePreserving (Prod.snd : Ω[k]→P[k]×X[k]) μ (B.prod Q) :=
    Measure.quasiMeasurePreserving_snd
  have hSupport := (h₁.comp h₂).ae hLoop
  have hgM : Measurable g := (continuous_crossoverCenterContinuumWindingSource d).measurable.mul
    ((crossoverComplexClip r hr).continuous.measurable.comp
      (continuous_crossoverCenterContinuumBorderAt τ d).measurable)
  have hg : Integrable g μ := (integrable_const (crossoverCenterSourceWeightRadius d *
      ‖crossoverComplexClip r hr‖)).mono' hgM.aestronglyMeasurable (by
    filter_upwards [hSupport] with z hz
    unfold g
    rw [norm_mul]
    exact mul_le_mul (norm_crossoverCenterContinuumWindingSource_le_on_loop d z hz)
      (BoundedContinuousFunction.norm_coe_le_norm _ _) (norm_nonneg _)
      (crossoverCenterSourceWeightRadius_pos d).le)
  rw [integral_prod g hg]
  apply integral_congr_ae
  refine .of_forall fun a ↦ integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [g,crossoverCenterContinuumWindingSource,mul_assoc]

end NHBandPoisson
