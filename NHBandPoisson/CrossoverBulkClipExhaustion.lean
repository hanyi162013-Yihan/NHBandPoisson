module

public import NHBandPoisson.CrossoverBulkContinuumCenterIdentification
public import NHBandPoisson.CrossoverBulkMicroscopicSchurTail

/-! Independent exhaustion of the radius of the strict Schur domain
and of the determinant test on the continuum side. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "Ω[" k "]" => (G[k]×I[k])×(P[k]×X[k])

theorem tendsto_integral_crossoverBulkCenter_independent_clips
    {k : ℕ} {τ : ℝ} (hτ : 0<τ) (d : F[k]→ℂ) :
    let hT : 0<τ/(2/3) := div_pos hτ (by norm_num)
    let B := crossoverCenterCompactBridge k hT
    let A := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let η := crossoverMicroscopicStrictSchurMeasure k
    let H := complexUnitaryHaar F[k]
    let μ := (H.prod η).prod ((B:Measure P[k]).prod (A:Measure X[k]))
    Tendsto (fun s : ℕ×ℕ ↦ ∫ z in (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (s.1:ℝ),
      crossoverCenterContinuumWindingSource d z*(crossoverComplexClip (s.2+1:ℝ)
        (by positivity) (crossoverCenterContinuumBorderAt τ d z)) ∂μ)
      (atTop ×ˢ atTop)
      (𝓝 (∫ z,crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z ∂μ)) := by
  intro hT B A η H μ
  let S (s : ℕ×ℕ) := (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (s.1:ℝ)
  let w (z : Ω[k]) := crossoverCenterContinuumWindingSource d z
  let D (z : Ω[k]) := crossoverCenterContinuumBorderAt τ d z
  let f (s : ℕ×ℕ) (z : Ω[k]) :=
    (S s).indicator (fun z ↦ w z*crossoverComplexClip (s.2+1:ℝ) (by positivity) (D z)) z
  have hS (s : ℕ×ℕ) : MeasurableSet (S s) := measurable_fst.snd Metric.isClosed_closedBall.measurableSet
  have hw : Measurable w := (continuous_crossoverCenterContinuumWindingSource d).measurable
  have hD : Measurable D := (continuous_crossoverCenterContinuumBorderAt τ d).measurable
  have hInt : Integrable (fun z ↦ w z*D z) μ := integrable_crossoverCenterCanonicalContinuumPin k hτ d
  have hfM (s : ℕ×ℕ) : Measurable (f s) :=
    (hw.mul ((crossoverComplexClip _ _).continuous.measurable.comp hD)).indicator (hS s)
  have hDom (s : ℕ×ℕ) (z : Ω[k]) : ‖f s z‖≤‖w z*D z‖ := by
    by_cases hz : z∈S s
    · simp only [f,indicator_of_mem hz,norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_crossoverComplexClip_le _ _) (norm_nonneg _)
    · simp only [f,indicator_of_notMem hz,norm_zero,norm_nonneg]
  have hfPt (z : Ω[k]) : Tendsto (fun s ↦ f s z) (atTop ×ˢ atTop) (𝓝 (w z*D z)) := by
    refine tendsto_const_nhds.congr' ?_
    have hfst : Tendsto (fun s : ℕ×ℕ ↦ (s.1:ℝ)) (atTop ×ˢ atTop) atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_fst
    have hsnd : Tendsto (fun s : ℕ×ℕ ↦ (s.2:ℝ)) (atTop ×ˢ atTop) atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_snd
    filter_upwards [hfst.eventually_ge_atTop ‖z.1.2‖,hsnd.eventually_ge_atTop ‖D z‖] with s hs hD₀
    have hmem : z∈S s := mem_closedBall_zero_iff.mpr hs
    have hNorm : ‖D z‖≤(s.2:ℝ)+1 := hD₀.trans (le_add_of_nonneg_right zero_le_one)
    simp only [f,indicator_of_mem hmem,crossoverComplexClip_eq_self_of_norm_le _ hNorm]
  refine (tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun s ↦ (hfM s).aestronglyMeasurable)
    (.of_forall fun s ↦ .of_forall (hDom s)) hInt.norm (.of_forall hfPt)).congr fun s ↦ ?_
  exact integral_indicator (hS s)

theorem integrable_and_enorm_integral_sub_le_of_clipping_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω→ℂ} (hf : Measurable f)
    (hg : Integrable g μ) {E : ℝ≥0∞} (hE : E≠⊤) (herr : (∫⁻ x,‖f x-g x‖ₑ ∂μ)≤E) :
    Integrable f μ ∧ ‖(∫ x,f x ∂μ)-(∫ x,g x ∂μ)‖ₑ≤E := by
  have hDiff : Integrable (fun x ↦ f x-g x) μ :=
    ⟨hf.aestronglyMeasurable.sub hg.aestronglyMeasurable,herr.trans_lt hE.lt_top⟩
  have hSum := hDiff.add hg
  have hfI : Integrable f μ := hSum.congr (.of_forall fun x ↦ sub_add_cancel (f x) (g x))
  refine ⟨hfI,?_⟩
  rw [← integral_sub hfI hg]
  exact (enorm_integral_le_lintegral_enorm _).trans herr

end NHBandPoisson
