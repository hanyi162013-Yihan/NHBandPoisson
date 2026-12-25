module

public import NHBandPoisson.CrossoverArcStepKernelAE

/-! A sharp interval multiplier on the source row is compatible with
strictly causal step-kernel approximation. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def crossoverArcSpatialKernel {E : Type*} [Zero E] (d : ℝ) (f : ℝ×ℝ→E) (p : ℝ×ℝ) : E :=
  if p.1∈Icc 0 d then f p else 0

private theorem ae_crossoverUnitSquare_first_pos_ne (d : ℝ) :
    ∀ᵐ p ∂crossoverUnitSquareMeasure, 0<p.1 ∧ p.1≠d := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let S : Set (ℝ×ℝ) := {p | 0<p.1 ∧ p.1≠d}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_eq_fun measurable_fst measurable_const).compl)
  have hν : ∀ᵐ x ∂ν, 0<x ∧ x≠d := by
    filter_upwards [
      ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Icc (a:=(0:ℝ)) (b:=1)),
      ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) (0:ℝ)),
      ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) d)] with x hx h₀ hd
    exact ⟨lt_of_le_of_ne hx.1 h₀.symm,hd⟩
  change ∀ᵐ p ∂ν.prod ν, p∈S
  exact (Measure.ae_prod_mem_iff_ae_ae_mem hS).mpr
    (hν.mono fun x hx ↦ .of_forall fun _ ↦ hx)

theorem continuousAt_crossoverArcSpatialKernel {E : Type*} [TopologicalSpace E] [Zero E]
    (d : ℝ) (f : ℝ×ℝ→E) {p : ℝ×ℝ} (hf : ContinuousAt f p)
    (h₀ : 0<p.1) (hd : p.1≠d) : ContinuousAt (crossoverArcSpatialKernel d f) p := by
  rcases lt_or_gt_of_ne hd with h | h
  · apply hf.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.tendsto (Ioo_mem_nhds h₀ h)] with q hq
    exact ite_eq_left (mem_Icc_of_Ioo hq)
  · apply (continuousAt_const (y:=(0:E))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.tendsto (Ioi_mem_nhds h)] with q hq
    exact ite_eq_right (fun hq' : q.1∈Icc (0:ℝ) d ↦ hq.not_ge hq'.2)

theorem tendsto_crossoverArcSpatialStepKernel_squaredError
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (d : ℝ) (f : ℝ×ℝ→E) (hf : Continuous f) :
    Tendsto (fun n ↦ ∫⁻ p, ENNReal.ofReal
      (‖(if p.2<p.1 then crossoverArcSpatialKernel d f p else 0)-
        crossoverCausalStepKernel n (crossoverArcSpatialKernel d f) p‖^2)
          ∂crossoverUnitSquareMeasure) atTop (𝓝 0) := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hf.continuousOn
  have hM₀ : 0≤M := (norm_nonneg (f (0,0))).trans
    (hM (0,0) ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩)
  refine tendsto_crossoverCausalStepKernel_squaredError_of_ae_continuous _
    (Measurable.ite (measurable_fst measurableSet_Icc) hf.measurable measurable_const)
    ((ae_crossoverUnitSquare_first_pos_ne d).mono fun _ h ↦
      continuousAt_crossoverArcSpatialKernel d f hf.continuousAt h.1 h.2) hM₀ ?_
  intro p hp
  unfold crossoverArcSpatialKernel
  split_ifs
  · exact hM p hp
  · simpa only [norm_zero] using hM₀

end NHBandPoisson
