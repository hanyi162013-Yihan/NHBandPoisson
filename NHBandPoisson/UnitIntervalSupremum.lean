module

public import NHBandPoisson.UnitDyadicSupNorm

/-! The signed supremum is continuous in the uniform topology. -/

@[expose] public noncomputable section

open Metric Set

namespace NHBandPoisson

def unitIntervalSupremum (f : C(unitInterval, ℝ)) : ℝ :=
  sSup (range f)

theorem bddAbove_range_unitIntervalPath (f : C(unitInterval, ℝ)) : BddAbove (range f) :=
  (isCompact_range f.continuous).bddAbove

theorem le_unitIntervalSupremum (f : C(unitInterval, ℝ)) (t : unitInterval) :
    f t ≤ unitIntervalSupremum f :=
  le_csSup (bddAbove_range_unitIntervalPath f) (mem_range_self t)

theorem unitIntervalSupremum_le (f : C(unitInterval, ℝ)) {b : ℝ} (h : ∀ t, f t ≤ b) :
    unitIntervalSupremum f ≤ b :=
  csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact h t)

theorem lipschitzWith_unitIntervalSupremum : LipschitzWith 1 unitIntervalSupremum := by
  apply LipschitzWith.mk_one
  intro f g
  have h (f g : C(unitInterval, ℝ)) : unitIntervalSupremum f ≤ unitIntervalSupremum g+dist f g := by
    apply unitIntervalSupremum_le
    intro t
    have hd := ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) t
    rw [Real.dist_eq] at hd
    linarith [le_abs_self (f t-g t),le_unitIntervalSupremum g t]
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [h g f,dist_comm g f],by linarith [h f g]⟩

theorem continuous_unitIntervalSupremum : Continuous unitIntervalSupremum :=
  lipschitzWith_unitIntervalSupremum.continuous

theorem lt_unitIntervalSupremum_iff (a : ℝ) (f : C(unitInterval, ℝ)) :
    a < unitIntervalSupremum f ↔ ∃ t : unitInterval, a < f t := by
  rw [unitIntervalSupremum,lt_csSup_iff (bddAbove_range_unitIntervalPath f) (range_nonempty _)]
  simp only [mem_range,exists_exists_eq_and]

theorem mul_csSup_range_of_nonneg {ι : Type*} [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hF : BddAbove (range f)) :
    c*sSup (range f) = sSup (range fun i ↦ c*f i) := by
  rcases hc.eq_or_lt with h | h
  · subst c
    simp
  · let e := OrderIso.mulLeft₀ c h
    change e (⨆ i, f i) = ⨆ i, e (f i)
    exact e.map_ciSup hF

end NHBandPoisson
