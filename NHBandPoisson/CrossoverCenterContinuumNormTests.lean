module

public import NHBandPoisson.CrossoverCenterContinuumPin

/-! The phase-compensated bounded tests are the nonnegative clipped
norm integrals of the continuum pin. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "Ω[" k "]" => (G[k]×I[k])×(P[k]×X[k])

theorem norm_crossoverCenterContinuumWindingSource_le_on_loop {k : ℕ}
    (d : F[k]→ℂ) (z : Ω[k]) (hLoop : z.2.1∈crossoverSourceCompactBasedLoopSet (k+1)) :
    ‖crossoverCenterContinuumWindingSource d z‖≤crossoverCenterSourceWeightRadius d := by
  unfold crossoverCenterContinuumWindingSource
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (norm_crossoverSourceCompactWindingSignTest_le _ _))).trans ?_
  exact norm_crossoverCenterSourceContinuumWeight_le _ _ _ _
    (norm_crossoverCenterAnchoredAngularPath_le_of_unitaries _ _ hLoop.1)

theorem integrable_crossoverCenterContinuumNormClip {k : ℕ} (τ : ℝ) (d : F[k]→ℂ)
    (μ : Measure Ω[k]) [IsFiniteMeasure μ]
    (hLoop : ∀ᵐ z ∂μ,z.2.1∈crossoverSourceCompactBasedLoopSet (k+1)) {r : ℝ} (hr : 0<r) :
    Integrable (fun z ↦ ‖crossoverCenterContinuumWindingSource d z‖ *
      min r ‖crossoverCenterContinuumBorderAt τ d z‖) μ := by
  let f (z : Ω[k]) := ‖crossoverCenterContinuumWindingSource d z‖*
    min r ‖crossoverCenterContinuumBorderAt τ d z‖
  have hM : Measurable f := (continuous_crossoverCenterContinuumWindingSource d).norm.measurable.mul
    (measurable_const.min (continuous_crossoverCenterContinuumBorderAt τ d).norm.measurable)
  have hn (z : Ω[k]) : 0≤f z := mul_nonneg (norm_nonneg _) (le_min hr.le (norm_nonneg _))
  refine (integrable_const (crossoverCenterSourceWeightRadius d*r)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [hLoop] with z hz
  rw [Real.norm_of_nonneg (hn z)]
  exact mul_le_mul (norm_crossoverCenterContinuumWindingSource_le_on_loop d z hz) (min_le_left _ _)
    (le_min hr.le (norm_nonneg _)) (crossoverCenterSourceWeightRadius_pos d).le

theorem ofReal_integral_crossoverCenterContinuumNormClip_eq_lintegral {k : ℕ} (τ : ℝ) (d : F[k]→ℂ)
    (μ : Measure Ω[k]) [IsFiniteMeasure μ]
    (hLoop : ∀ᵐ z ∂μ,z.2.1∈crossoverSourceCompactBasedLoopSet (k+1)) {r : ℝ} (hr : 0<r) :
    ENNReal.ofReal (∫ z, ‖crossoverCenterContinuumWindingSource d z‖ *
      min r ‖crossoverCenterContinuumBorderAt τ d z‖ ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖crossoverCenterContinuumWindingSource d z‖ *
        min r ‖crossoverCenterContinuumBorderAt τ d z‖) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_crossoverCenterContinuumNormClip τ d μ hLoop hr)
    (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (le_min hr.le (norm_nonneg _)))

theorem integral_crossoverCenterContinuumCompensatedNormClip {k : ℕ}
    (τ : ℝ) (d : F[k]→ℂ) (μ : Measure Ω[k])
    (hLoop : ∀ᵐ z ∂μ,z.2.1∈crossoverSourceCompactBasedLoopSet (k+1)) {r : ℝ} (hr : 0<r) :
    (∫ z,crossoverSourceCompactWindingSignTest (k+1) (k+1) z.2.1 *
      ((crossoverCenterSourcePhaseCompensator z.1.1 d z.2.1*crossoverCenterContinuumSourceAt d z) *
        crossoverCenterNormClip r hr (crossoverCenterContinuumBorderAt τ d z)) ∂μ) =
      (((∫ z, ‖crossoverCenterContinuumWindingSource d z‖ *
        min r ‖crossoverCenterContinuumBorderAt τ d z‖ ∂μ):ℝ):ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hLoop] with z hz
  rw [← mul_assoc,crossoverCenterContinuumPhaseCompensated_eq_norm d z hz,
    crossoverCenterNormClip_apply hr,Complex.ofReal_mul]

theorem integral_prod_crossoverCenterContinuumCompensatedNormClip {k : ℕ}
    (τ : ℝ) (d : F[k]→ℂ) (α : Measure (G[k]×I[k])) (B : Measure P[k]) (Q : Measure X[k])
    [IsFiniteMeasure α] [IsFiniteMeasure B] [IsFiniteMeasure Q]
    (hLoop : ∀ᵐ v ∂B,v∈crossoverSourceCompactBasedLoopSet (k+1)) {r : ℝ} (hr : 0<r) :
    (∫ a,∫ v,crossoverSourceCompactWindingSignTest (k+1) (k+1) v.1 *
      ((crossoverCenterSourcePhaseCompensator a.1 d v.1*crossoverCenterContinuumSourceAt d (a,v)) *
        crossoverCenterNormClip r hr (crossoverCenterContinuumBorderAt τ d (a,v))) ∂B.prod Q ∂α) =
      (((∫ z, ‖crossoverCenterContinuumWindingSource d z‖ *
        min r ‖crossoverCenterContinuumBorderAt τ d z‖ ∂α.prod (B.prod Q)):ℝ):ℂ) := by
  let μ := α.prod (B.prod Q)
  let f (z : Ω[k]) := ‖crossoverCenterContinuumWindingSource d z‖ *
    min r ‖crossoverCenterContinuumBorderAt τ d z‖
  let g (z : Ω[k]) := crossoverSourceCompactWindingSignTest (k+1) (k+1) z.2.1 *
    ((crossoverCenterSourcePhaseCompensator z.1.1 d z.2.1*crossoverCenterContinuumSourceAt d z) *
      crossoverCenterNormClip r hr (crossoverCenterContinuumBorderAt τ d z))
  let h₁ : QuasiMeasurePreserving (Prod.fst : P[k]×X[k]→P[k]) (B.prod Q) B :=
    Measure.quasiMeasurePreserving_fst
  let h₂ : QuasiMeasurePreserving (Prod.snd : Ω[k]→P[k]×X[k]) μ (B.prod Q) :=
    Measure.quasiMeasurePreserving_snd
  have hSupport := (h₁.comp h₂).ae hLoop
  have hEq : (fun z ↦ (f z:ℂ)) =ᵐ[μ] g := by
    filter_upwards [hSupport] with z hz
    unfold f g
    rw [← mul_assoc,crossoverCenterContinuumPhaseCompensated_eq_norm d z hz,
      crossoverCenterNormClip_apply hr,Complex.ofReal_mul]
  have hg : Integrable g μ := (integrable_crossoverCenterContinuumNormClip τ d μ hSupport hr).ofReal.congr hEq
  change (∫ a,∫ v,g (a,v) ∂B.prod Q ∂α)=(((∫ z,f z ∂μ):ℝ):ℂ)
  rw [← integral_prod g hg,← integral_complex_ofReal]
  exact integral_congr_ae hEq.symm

end NHBandPoisson
