module

public import NHBandPoisson.UniformLabelSelection
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-! Taking the product with the open unit uniform probability
preserves weak convergence of finite measures. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def finiteMeasureProdOpenUnit {X : Type*} [MeasurableSpace X] (M : FiniteMeasure X) :
    FiniteMeasure (X × ℝ) :=
  ⟨M.toMeasure.prod openUnitUniform,inferInstance⟩

theorem measurable_finiteMeasureProdOpenUnit {X : Type*} [MeasurableSpace X] :
    Measurable (finiteMeasureProdOpenUnit (X := X)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun M : FiniteMeasure X ↦ M.toMeasure.prod openUnitUniform A)
  simp_rw [Measure.prod_apply hA]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hA)).comp measurable_subtype_coe

theorem tendsto_finiteMeasureProdOpenUnit {X ι : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] {l : Filter ι} {N : ι → FiniteMeasure X} {M : FiniteMeasure X}
    (h : Tendsto N l (𝓝 M)) :
    Tendsto (fun n ↦ finiteMeasureProdOpenUnit (N n)) l (𝓝 (finiteMeasureProdOpenUnit M)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  let J (x : X) := ∫ u,f (x,u) ∂openUnitUniform
  have hCont : Continuous J := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro z hz
    change Tendsto (fun n ↦ ∫ u,f (z n,u) ∂openUnitUniform) atTop (𝓝 (J x))
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun u ↦ f.norm_coe_le_norm (z n,u))
    exact ae_of_all _ fun u ↦ (f.continuous.tendsto (x,u)).comp (hz.prodMk_nhds tendsto_const_nhds)
  have hBound (x : X) : ‖J x‖ ≤ ‖f‖ := by
    have hJ := norm_integral_le_of_norm_le_const (μ := openUnitUniform)
      (ae_of_all _ fun u ↦ f.norm_coe_le_norm (x,u))
    simpa only [probReal_univ,mul_one] using hJ
  let g : BoundedContinuousFunction X ℝ := ⟨⟨J,hCont⟩,⟨2*‖f‖,fun x y ↦ by
    rw [Real.dist_eq,← Real.norm_eq_abs,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hBound x) (hBound y))⟩⟩
  have hF (P : FiniteMeasure X) :
      (∫ p,f p ∂(finiteMeasureProdOpenUnit P).toMeasure) = ∫ x,g x ∂P.toMeasure := by
    exact integral_prod _ (f.integrable (P.toMeasure.prod openUnitUniform))
  simpa only [hF] using
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h g

end NHBandPoisson
