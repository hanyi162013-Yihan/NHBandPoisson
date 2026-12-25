module

public import NHBandPoisson.CrossoverCenterAbsolutePathTests
public import NHBandPoisson.CrossoverCenterPhysicalTensorJoint
public import NHBandPoisson.CrossoverCenterWeightedClipExhaustion
public import NHBandPoisson.CrossoverCenterBoundedStrictIntegral

/-! The continuum pin as a single measurable product integrand in the
Haar anchor, strict entries, compact bridge, and positive frame. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "Ω[" k "]" => (G[k]×I[k])×(P[k]×X[k])

def crossoverCenterContinuumSourceAt {k : ℕ} (d : F[k]→ℂ) (z : Ω[k]) : ℂ :=
  crossoverCenterSourceContinuumWeight z.1.1 d (schurFlagUpperOfSpectral d z.1.2) (z.2.2,z.2.1)

def crossoverCenterContinuumBorderAt {k : ℕ} (τ : ℝ) (d : F[k]→ℂ) (z : Ω[k]) : ℂ :=
  let T := crossoverTensorSource (diagonal d) (schurFlagUpperOfSpectral d z.1.2)
  let A := crossoverPhysicalTensorPaths z.1.1 T (Real.sqrt (crossoverBrownianTime τ))
    (crossoverPhysicalLimitGram z.2.2) z.2.1
  crossoverBlockEulerResponseDeterminant A.1 A.2

def crossoverCenterContinuumWindingSource {k : ℕ} (d : F[k]→ℂ) (z : Ω[k]) : ℂ :=
  crossoverSourceCompactWindingSignTest (k+1) (k+1) z.2.1*crossoverCenterContinuumSourceAt d z

theorem continuous_crossoverCenterContinuumSourceAt {k : ℕ} (d : F[k]→ℂ) :
    Continuous (crossoverCenterContinuumSourceAt d) := by
  let a (z : Ω[k]) := (z.1.1,z.2.1)
  let t (z : Ω[k]) := (schurFlagUpperOfSpectral d z.1.2,z.2.2)
  have ha : Continuous a := continuous_fst.fst.prodMk continuous_snd.fst
  have hT : Continuous (fun z : Ω[k] ↦ schurFlagUpperOfSpectral d z.1.2) :=
    continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_fst.snd)
  have ht : Continuous t := hT.prodMk continuous_snd.snd
  change Continuous (fun z ↦ Complex.exp
    (crossoverCenterAngularContinuumAction (a z).1 d (a z).2-
      (crossoverSourcePositiveContinuumCost (t z).1 (t z).2:ℂ)))
  exact Complex.continuous_exp.comp (((continuous_crossoverCenterAngularContinuumAction_anchor d).comp ha).sub
    (Complex.continuous_ofReal.comp (continuous_crossoverSourcePositiveContinuumCost_joint.comp ht)))

set_option maxHeartbeats 3500000 in
theorem continuous_crossoverCenterContinuumBorderAt {k : ℕ} (τ : ℝ) (d : F[k]→ℂ) :
    Continuous (crossoverCenterContinuumBorderAt τ d) := by
  let T (z : Ω[k]) := crossoverTensorSource (diagonal d) (schurFlagUpperOfSpectral d z.1.2)
  have hS : Continuous (fun z : Ω[k] ↦ schurFlagUpperOfSpectral d z.1.2) :=
    continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_fst.snd)
  have hT : Continuous T := by
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    change Continuous (fun z : Ω[k] ↦
      (1:M[k]) i p*diagonal d j q-schurFlagUpperOfSpectral d z.1.2 i p*(1:M[k]) j q)
    exact continuous_const.sub ((hS.matrix_elem i p).mul continuous_const)
  have hG : Continuous (fun z : Ω[k] ↦ crossoverPhysicalLimitGram z.2.2) :=
    continuous_crossoverPhysicalLimitGram.comp continuous_snd.snd
  let f (z : Ω[k]) := ((z.1.1,T z),(((Real.sqrt (crossoverBrownianTime τ):ℝ):ℂ),
    (crossoverPhysicalLimitGram z.2.2,z.2.1)))
  have hf : Continuous f := (continuous_fst.fst.prodMk hT).prodMk
    (continuous_const.prodMk (hG.prodMk continuous_snd.fst))
  let g (z : Ω[k]) := crossoverPhysicalTensorPaths (f z).1.1 (f z).1.2
    (f z).2.1 (f z).2.2.1 (f z).2.2.2
  have hg : Continuous g := continuous_crossoverPhysicalTensorPaths_joint.comp hf
  change Continuous (fun z ↦ crossoverBlockEulerResponseDeterminant (g z).1 (g z).2)
  exact continuous_crossoverBlockEulerResponseDeterminant.comp hg

theorem continuous_crossoverCenterContinuumWindingSource {k : ℕ} (d : F[k]→ℂ) :
    Continuous (crossoverCenterContinuumWindingSource d) :=
  ((crossoverSourceCompactWindingSignTest _ _).continuous.comp continuous_snd.fst).mul
    (continuous_crossoverCenterContinuumSourceAt d)

theorem crossoverCenterContinuumPhaseCompensated_eq_norm {k : ℕ} (d : F[k]→ℂ) (z : Ω[k])
    (hLoop : z.2.1∈crossoverSourceCompactBasedLoopSet (k+1)) :
    crossoverSourceCompactWindingSignTest (k+1) (k+1) z.2.1 *
      (crossoverCenterSourcePhaseCompensator z.1.1 d z.2.1*crossoverCenterContinuumSourceAt d z) =
      (‖crossoverCenterContinuumWindingSource d z‖:ℂ) := by
  let p : CrossoverSourceCompactBasedLoop (k+1) := ⟨z.2.1,hLoop⟩
  have h := crossoverCenterSourcePhaseCompensator_mul_source_on_loop z.1.1 d
    (schurFlagUpperOfSpectral d z.1.2) z.2.2 p
  refine h.trans ?_
  change (‖crossoverCenterContinuumSourceAt d z‖:ℂ) = _
  rw [crossoverCenterContinuumWindingSource,norm_mul,
    show ‖crossoverSourceCompactWindingSignTest (k+1) (k+1) z.2.1‖=1 from by
      change ‖crossoverSourceCompactWindingSignTest (k+1) (k+1) p.val‖=1
      rw [crossoverSourceCompactWindingSignTest_apply,norm_zpow,norm_neg,norm_one,_root_.one_zpow],one_mul]

theorem integrable_crossoverCenterContinuumPin_of_clippedBounds {k : ℕ} (τ : ℝ) (d : F[k]→ℂ)
    (μ : Measure Ω[k]) (R : ℕ→ℝ) (hR : ∀ j,0<R j) (hRinf : Tendsto R atTop atTop)
    {C : ℝ≥0∞} (hC : C≠⊤)
    (hBound : ∀ j, (∫⁻ z in (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (R j),
      ENNReal.ofReal (‖crossoverCenterContinuumWindingSource d z‖*
        min (R j) ‖crossoverCenterContinuumBorderAt τ d z‖) ∂μ)≤C) :
    Integrable (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z) μ := by
  refine integrable_weightedCrossoverDeterminant_of_normClip μ
    (continuous_crossoverCenterContinuumWindingSource d).measurable
    (continuous_crossoverCenterContinuumBorderAt τ d).measurable
    (fun j ↦ (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (R j))
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet.preimage measurable_fst.snd) ?_
    R hR hRinf hC hBound
  intro z
  filter_upwards [hRinf.eventually_ge_atTop ‖z.1.2‖] with j hj
  exact mem_closedBall_zero_iff.mpr hj

theorem tendsto_integral_crossoverCenterContinuumPin_clip_exhaustion {k : ℕ} (τ : ℝ) (d : F[k]→ℂ)
    (μ : Measure Ω[k]) (R : ℕ→ℝ) (hR : ∀ j,0<R j) (hRinf : Tendsto R atTop atTop)
    (hInt : Integrable (fun z ↦
      crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z) μ) :
    Tendsto (fun j ↦ ∫ z in (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (R j),
      crossoverCenterContinuumWindingSource d z*crossoverComplexClip (R j) (hR j)
        (crossoverCenterContinuumBorderAt τ d z) ∂μ) atTop
      (𝓝 (∫ z,crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z ∂μ)) := by
  refine tendsto_integral_weightedCrossoverDeterminant_clip_exhaustion μ
    (continuous_crossoverCenterContinuumWindingSource d).measurable
    (continuous_crossoverCenterContinuumBorderAt τ d).measurable
    (fun j ↦ (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (R j))
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet.preimage measurable_fst.snd) ?_
    R hR hRinf hInt
  intro z
  filter_upwards [hRinf.eventually_ge_atTop ‖z.1.2‖] with j hj
  exact mem_closedBall_zero_iff.mpr hj

end NHBandPoisson
