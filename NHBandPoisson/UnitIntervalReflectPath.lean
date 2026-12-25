module

public import NHBandPoisson.UnitIntervalBridge

/-! Reflection through the value at a specified time is continuous in the
path and in the time of reflection. -/

@[expose] public noncomputable section

open scoped Topology

namespace NHBandPoisson

def unitIntervalMinTime (s : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun t ↦ min t s,continuous_id.min continuous_const⟩

def unitIntervalReflectPath (s : unitInterval) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (2:ℝ) • f.comp (unitIntervalMinTime s)-f

theorem unitIntervalReflectPath_apply (s : unitInterval) (f : C(unitInterval, ℝ)) (t : unitInterval) :
    unitIntervalReflectPath s f t = 2*f (min t s)-f t := rfl

theorem unitIntervalReflectPath_apply_of_le {s t : unitInterval} (h : t ≤ s)
    (f : C(unitInterval, ℝ)) : unitIntervalReflectPath s f t = f t := by
  rw [unitIntervalReflectPath_apply,min_eq_left h]
  ring

theorem unitIntervalReflectPath_apply_of_ge {s t : unitInterval} (h : s ≤ t)
    (f : C(unitInterval, ℝ)) : unitIntervalReflectPath s f t = 2*f s-f t := by
  rw [unitIntervalReflectPath_apply,min_eq_right h]

@[simp] theorem unitIntervalReflectPath_one : unitIntervalReflectPath 1 = id := by
  funext f
  ext t
  exact unitIntervalReflectPath_apply_of_le t.2.2 f

theorem unitIntervalReflectPath_involutive (s : unitInterval) :
    Function.Involutive (unitIntervalReflectPath s) := by
  intro f
  ext t
  rcases le_total t s with h | h
  · rw [unitIntervalReflectPath_apply_of_le h,unitIntervalReflectPath_apply_of_le h]
  · rw [unitIntervalReflectPath_apply_of_ge h,unitIntervalReflectPath_apply_of_le le_rfl,
      unitIntervalReflectPath_apply_of_ge h]
    ring

theorem continuous_unitIntervalReflectPath (s : unitInterval) :
    Continuous (unitIntervalReflectPath s) := by
  exact ((ContinuousMap.compCLM ℝ ℝ (unitIntervalMinTime s)).continuous.const_smul (2:ℝ)).sub continuous_id

private theorem dist_min_time_le (t s r : unitInterval) : dist (min t s) (min t r) ≤ dist s r := by
  change |min (t:ℝ) (s:ℝ)-min (t:ℝ) (r:ℝ)| ≤ |(s:ℝ)-(r:ℝ)|
  simpa using abs_min_sub_min_le_max (t:ℝ) (s:ℝ) (t:ℝ) (r:ℝ)

theorem continuous_unitIntervalReflectPath_time (f : C(unitInterval, ℝ)) :
    Continuous (fun s ↦ unitIntervalReflectPath s f) := by
  have hf := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
  apply Metric.uniformContinuous_iff.mpr ?_ |>.continuous
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := hf (ε/4) (by positivity)
  refine ⟨δ,hδ,fun {s r} hsr ↦ lt_of_le_of_lt (b:=ε/2) ?_ (by linarith)⟩
  apply (ContinuousMap.dist_le (show 0 ≤ ε/2 by positivity)).2
  intro t
  have h := hfδ ((dist_min_time_le t s r).trans_lt hsr)
  rw [Real.dist_eq] at h ⊢
  simp only [unitIntervalReflectPath_apply]
  rw [show 2*f (min t s)-f t-(2*f (min t r)-f t) = 2*(f (min t s)-f (min t r)) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

end NHBandPoisson
