module

public import NHBandPoisson.Definition19Metric
public import NHBandPoisson.Definition19HeatGaussian
public import NHBandPoisson.Definition19HeatChart

/-! The free transition in the pinned unitary schedules has generator
T Δ/2. Here Δ is the trace of the Hessian in Frobenius normal
coordinates. This local calculation uses the heat kernel itself
and applies at every starting point, without a character expansion
of the test function. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "E" => EuclideanSpace ℝ (Fin k × Fin k)

/-- Each line in the coordinates used by the Hessian follows the
unitary curve whose velocity and normal acceleration were computed
in Definition19Metric. -/
theorem definition19NormalTest_ray (f : G → ℝ) (U : G) (x : E) (s : ℝ) :
    definition19NormalTest (fun V ↦ f (U * V)) (s • x) =
      f (definition19UnitaryRay U x.ofLp s) := rfl

theorem definition19Unitary_generator_one (hk : 0 < k) (f : G → ℝ)
    (hf : Continuous f) (hg : ContDiff ℝ 3 (definition19NormalTest f)) :
    Tendsto (fun t : ℝ ↦ ((∫ u, f u ∂(crossoverCompactHeatLaw k t : Measure G)) - f 1)/t)
      (𝓝[>] (0:ℝ)) (𝓝 ((1/2:ℝ) * definition19UnitaryLaplacian f)) := by
  have h := (definition19_heat_chart k hk f hf).add (definition19_heat_gaussian f hf hg)
  rw [zero_add] at h
  refine h.congr fun t ↦ ?_
  rw [← add_div, sub_add_sub_cancel]

/-- Generator in the time scale of the unit interval. -/
theorem definition19Unitary_generator (hk : 0 < k) {T : ℝ} (hT : 0 < T)
    (U : G) (f : G → ℝ) (hf : Continuous f)
    (hg : ContDiff ℝ 3 (definition19NormalTest fun V ↦ f (U * V))) :
    Tendsto (fun s : ℝ ↦ ((∫ V, f (U * V) ∂(crossoverCompactHeatLaw k (s*T) : Measure G))
      - f U)/s) (𝓝[>] (0:ℝ)) (𝓝 (T/2 * definition19UnitaryLaplacian fun V ↦ f (U * V))) := by
  have h := definition19Unitary_generator_one hk (fun V ↦ f (U * V))
    (hf.comp (continuous_const.mul continuous_id)) hg
  have ht : Tendsto (fun s : ℝ ↦ s*T) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [zero_mul, id] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).mul_const T)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hs hT
  rw [show T/2 = T * (1/2) by ring, mul_assoc]
  refine ((h.comp ht).const_mul T).congr fun s ↦ ?_
  rw [Function.comp_apply, mul_one, div_mul_eq_div_div, mul_div_cancel₀ _ hT.ne']

end NHBandPoisson
