module

public import NHBandPoisson.FiniteMeasureAllocationKernel
public import Mathlib.MeasureTheory.Measure.Real

/-! An event rare under the source laws stays rare after conditioning
on events whose probabilities have a positive limit. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measureReal_normalizedRestrict_of_rare
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (E D : ∀ n,Set (Ω n)) (hE : ∀ n,MeasurableSet (E n))
    {p : ℝ} (hp : 0<p) (hMass : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 p))
    (hRare : Tendsto (fun n ↦ (μ n).real (D n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (normalizeMeasureOr (μ n) ((μ n).restrict (E n))).real (D n)) atTop (𝓝 0) := by
  have hRatio := hRare.div hMass hp.ne'
  rw [zero_div] at hRatio
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hRatio
  filter_upwards [(tendsto_order.mp hMass).1 0 hp] with n hn
  have hN : (μ n) (E n)≠0 := fun hz ↦ hn.ne' (by simp [measureReal_def,hz])
  have hEq : normalizeMeasureOr (μ n) ((μ n).restrict (E n))=cond (μ n) (E n) := by
    rw [normalizeMeasureOr,Measure.restrict_apply_univ,ite_eq_right hN,ProbabilityTheory.cond,
      ProbabilityTheory.cond,Measure.restrict_univ,Measure.restrict_apply_univ]
  rw [hEq,measureReal_def,cond_apply (hE n),ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top (μ n) _) (measure_mono inter_subset_right))
    (inv_nonneg.mpr measureReal_nonneg)

end NHBandPoisson
