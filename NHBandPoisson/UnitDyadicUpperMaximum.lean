module

public import NHBandPoisson.UnitIntervalSupremum

/-! A countable grid readout recovers the signed supremum of bounded
profiles that start nonnegative and admit dyadic lower limits. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def unitDyadicUpperMaximum (g : unitInterval → ℝ) : ℝ :=
  unitDyadicAbsSup (fun t ↦ max 0 (g t))

theorem measurable_unitDyadicUpperMaximum {Ω : Type*} [MeasurableSpace Ω] {G : Ω → unitInterval → ℝ}
    (hG : ∀ (m : ℕ) (i : Fin (2^m+1)), Measurable (fun p ↦ G p (unitDyadicGrid m i))) :
    Measurable (fun p ↦ unitDyadicUpperMaximum (G p)) :=
  measurable_unitDyadicAbsSup (fun m i ↦ measurable_const.max (hG m i))

private def positivePartPath (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ max 0 (f t),continuous_const.max f.continuous⟩

private theorem norm_positivePartPath (f : C(unitInterval, ℝ)) :
    ‖positivePartPath f‖ = max 0 (unitIntervalSupremum f) := by
  apply le_antisymm
  · apply ((positivePartPath f).norm_le (le_max_left _ _)).mpr
    intro t
    change ‖max 0 (f t)‖ ≤ _
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le_max_left _ (le_unitIntervalSupremum f t)
  · apply max_le (norm_nonneg _)
    apply unitIntervalSupremum_le
    intro t
    have h := (positivePartPath f).norm_coe_le_norm t
    change ‖max 0 (f t)‖ ≤ _ at h
    rw [Real.norm_of_nonneg (le_max_left _ _)] at h
    exact (le_max_right _ _).trans h

theorem abs_unitDyadicUpperMaximum_sub_le {g : unitInterval → ℝ} {f : C(unitInterval, ℝ)}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t : unitInterval, |g t-f t| ≤ ε) :
    |unitDyadicUpperMaximum g-max 0 (unitIntervalSupremum f)| ≤ ε := by
  rw [← norm_positivePartPath f]
  apply abs_unitDyadicAbsSup_sub_norm_le hε
  intro t
  change |max 0 (g t)-max 0 (f t)| ≤ ε
  have h' := abs_max_sub_max_le_abs (g t) (f t) (0:ℝ)
  rw [max_comm (g t) 0,max_comm (f t) 0] at h'
  exact h'.trans (h t)

theorem unitDyadicUpperMaximum_eq_csSup {g : unitInterval → ℝ} (h₀ : 0 ≤ g 0)
    (hB : ∃ M : ℝ, ∀ t : unitInterval, |g t| ≤ M)
    (hG : ∀ t : unitInterval, Tendsto (fun m : ℕ ↦ g (unitDyadicLower m t)) atTop (𝓝 (g t))) :
    unitDyadicUpperMaximum g = sSup (range g) := by
  obtain ⟨M,hM⟩ := hB
  have hB : BddAbove (range g) := ⟨M,by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (hM t)⟩
  have hC : BddAbove (range fun t : unitInterval ↦ |max 0 (g t)|) := by
    refine ⟨max 0 M,?_⟩
    rintro _ ⟨t,rfl⟩
    change |max 0 (g t)| ≤ max 0 M
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le_max_left _ ((le_abs_self _).trans (hM t))
  have h := unitDyadicAbsSup_eq_csSup (g:=fun t ↦ max 0 (g t)) (by
    refine ⟨max 0 M,fun t ↦ ?_⟩
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le_max_left _ ((le_abs_self _).trans (hM t)))
    (fun t ↦ tendsto_const_nhds.max (hG t))
  change unitDyadicUpperMaximum g = _ at h
  rw [h]
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    change |max 0 (g t)| ≤ sSup (range g)
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (h₀.trans (le_csSup hB (mem_range_self _))) (le_csSup hB (mem_range_self _))
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    have h' : |max 0 (g t)| ≤ sSup (range fun t : unitInterval ↦ |max 0 (g t)|) :=
      le_csSup hC (mem_range_self _)
    rw [abs_of_nonneg (le_max_left _ _)] at h'
    exact (le_max_right _ _).trans h'

end NHBandPoisson
