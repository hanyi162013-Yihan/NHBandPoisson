module

public import NHBandPoisson.UnitIntervalFirstHit

/-! Reflection at the first closed hit fixes the path until that hit.
The transformation is a measurable involution. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

def unitIntervalReflectFirstAbove (a : ℝ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  unitIntervalReflectPath (unitIntervalFirstAbove a f) f

def unitIntervalReflectFirstHit (a : ℝ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  unitIntervalReflectPath (unitIntervalFirstHit a f) f

theorem tendsto_unitDyadicReflectPath (a : ℝ) (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ unitDyadicReflectPath n a f) atTop (𝓝 (unitIntervalReflectFirstAbove a f)) :=
  ((continuous_unitIntervalReflectPath_time f).tendsto _).comp (tendsto_unitDyadicFirstAbove a f)

theorem tendsto_unitIntervalReflectFirstAbove
    {A : ℕ → ℝ} {a : ℝ} (hA : Tendsto A atTop (𝓝 a)) (hBelow : ∀ n, A n < a)
    (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ unitIntervalReflectFirstAbove (A n) f) atTop (𝓝 (unitIntervalReflectFirstHit a f)) :=
  ((continuous_unitIntervalReflectPath_time f).tendsto _).comp
    (tendsto_unitIntervalFirstAbove_of_tendsto_level hA hBelow f)

theorem measurable_unitIntervalReflectFirstAbove (a : ℝ) : Measurable (unitIntervalReflectFirstAbove a) :=
  measurable_of_tendsto_metrizable (fun n ↦ measurable_unitDyadicReflectPath n a)
    (tendsto_pi_nhds.mpr (tendsto_unitDyadicReflectPath a))

theorem exists_unitInterval_hit_approximating_levels (a : ℝ) :
    ∃ A : ℕ → ℝ, Tendsto A atTop (𝓝 a) ∧ ∀ n, A n < a := by
  refine ⟨fun n ↦ a-((n:ℝ)+1)⁻¹,?_,fun n ↦ sub_lt_self _ (by positivity)⟩
  have h : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa only [sub_zero] using ((tendsto_const_nhds (x:=a)).sub h)

theorem measurable_unitIntervalReflectFirstHit (a : ℝ) : Measurable (unitIntervalReflectFirstHit a) := by
  obtain ⟨A,hA,hBelow⟩ := exists_unitInterval_hit_approximating_levels a
  exact measurable_of_tendsto_metrizable (fun n ↦ measurable_unitIntervalReflectFirstAbove (A n))
    (tendsto_pi_nhds.mpr (tendsto_unitIntervalReflectFirstAbove hA hBelow))

theorem unitIntervalReflectFirstHit_apply_before {a : ℝ} {f : C(unitInterval, ℝ)} {t : unitInterval}
    (ht : t ≤ unitIntervalFirstHit a f) : unitIntervalReflectFirstHit a f t = f t :=
  unitIntervalReflectPath_apply_of_le ht f

theorem unitIntervalReflectFirstHit_apply_after {a : ℝ} {f : C(unitInterval, ℝ)} {t : unitInterval}
    (hStart : f 0 ≤ a) (hHit : ∃ s, a ≤ f s) (ht : unitIntervalFirstHit a f ≤ t) :
    unitIntervalReflectFirstHit a f t = 2*a-f t := by
  rw [unitIntervalReflectFirstHit,unitIntervalReflectPath_apply_of_ge ht,unitIntervalFirstHit_value hStart hHit]

@[simp] theorem unitIntervalReflectFirstHit_zero (a : ℝ) (f : C(unitInterval, ℝ)) :
    unitIntervalReflectFirstHit a f 0 = f 0 :=
  unitIntervalReflectFirstHit_apply_before (unitIntervalFirstHit a f).2.1

theorem unitIntervalReflectFirstHit_firstHit (a : ℝ) (f : C(unitInterval, ℝ)) :
    unitIntervalFirstHit a (unitIntervalReflectFirstHit a f) = unitIntervalFirstHit a f := by
  apply le_antisymm
  · rcases unitIntervalFirstHit_mem_or_eq_one a f with h | h
    · apply unitIntervalFirstHit_le
      rwa [unitIntervalReflectFirstHit_apply_before le_rfl]
    · rw [h]
      exact (unitIntervalFirstHit a (unitIntervalReflectFirstHit a f)).2.2
  · apply le_unitIntervalFirstOf
    intro t ht
    apply le_of_not_gt
    intro h
    change a ≤ unitIntervalReflectFirstHit a f t at ht
    rw [unitIntervalReflectFirstHit_apply_before h.le] at ht
    exact h.not_ge (unitIntervalFirstHit_le ht)

theorem unitIntervalReflectFirstHit_involutive (a : ℝ) :
    Involutive (unitIntervalReflectFirstHit a) := by
  intro f
  change unitIntervalReflectPath (unitIntervalFirstHit a (unitIntervalReflectFirstHit a f))
    (unitIntervalReflectFirstHit a f) = f
  rw [unitIntervalReflectFirstHit_firstHit]
  exact unitIntervalReflectPath_involutive _ f

theorem unitIntervalReflectFirstHit_eq_self_of_no_hit {a : ℝ} {f : C(unitInterval, ℝ)}
    (h : ∀ t, f t < a) : unitIntervalReflectFirstHit a f = f := by
  rcases unitIntervalFirstHit_mem_or_eq_one a f with h' | h'
  · exact ((h _).not_ge h').elim
  · rw [unitIntervalReflectFirstHit,h',unitIntervalReflectPath_one,id_eq]

end NHBandPoisson
