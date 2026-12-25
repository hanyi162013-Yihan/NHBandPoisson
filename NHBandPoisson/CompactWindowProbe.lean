module

public import NHBandPoisson.PlanarVagueWindowContinuity
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Approximate each compact window indicator by compactly supported
continuous functions with one common compact support bound. -/

@[expose] public section

open Filter MeasureTheory Metric Set Function
open scoped ENNReal NNReal Topology CompactlySupported

namespace NHBandPoisson

noncomputable def compactWindowProbe {B : Set ℂ} (hB : IsCompact B) (n : ℕ) : C_c(ℂ, ℝ) := by
  let δ : ℝ := 1/(n+1:ℝ)
  have hδ : 0<δ := by positivity
  let u := thickenedIndicator hδ B
  let g : C(ℂ, ℝ) := ⟨fun z ↦ (u z:ℝ),NNReal.continuous_coe.comp u.continuous⟩
  refine ⟨g,?_⟩
  have hSub : Function.support g⊆cthickening δ B := by
    intro z hz
    by_contra hn
    have hh : z∉thickening δ B := fun h ↦ hn (thickening_subset_cthickening δ B h)
    exact hz (by change (u z:ℝ)=0; rw [show u z=0 from thickenedIndicator_zero hδ B hh,NNReal.coe_zero])
  exact hB.cthickening.of_isClosed_subset isClosed_closure (closure_minimal hSub isClosed_cthickening)

theorem compactWindowProbe_nonneg {B : Set ℂ} (hB : IsCompact B) (n : ℕ) (z : ℂ) :
    0≤compactWindowProbe hB n z := NNReal.zero_le_coe

theorem compactWindowProbe_le_one {B : Set ℂ} (hB : IsCompact B) (n : ℕ) (z : ℂ) :
    compactWindowProbe hB n z≤1 := by
  change ((thickenedIndicator (by positivity : 0<1/(n+1:ℝ)) B z:ℝ≥0):ℝ)≤1
  exact_mod_cast thickenedIndicator_le_one (by positivity : 0<1/(n+1:ℝ)) B z

theorem compactWindowProbe_eq_zero_of_notMem_cthickening {B : Set ℂ} (hB : IsCompact B) (n : ℕ)
    {z : ℂ} (hz : z∉cthickening 1 B) : compactWindowProbe hB n z=0 := by
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hr : 1/(n+1:ℝ)≤1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hOut : z∉thickening (1/(n+1:ℝ)) B :=
    fun h ↦ hz (thickening_subset_cthickening_of_le hr B h)
  change ((thickenedIndicator (by positivity : 0<1/(n+1:ℝ)) B z:ℝ≥0):ℝ)=0
  rw [thickenedIndicator_zero _ _ hOut,NNReal.coe_zero]

theorem tendsto_compactWindowProbe {B : Set ℂ} (hB : IsCompact B) (z : ℂ) :
    Tendsto (fun n ↦ compactWindowProbe hB n z) atTop (𝓝 (B.indicator 1 z)) := by
  let δ (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hδ (n : ℕ) : 0<δ n := by unfold δ; positivity
  have hLim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hδ hLim B) z
  rw [hB.isClosed.closure_eq] at he
  have h := NNReal.continuous_coe.continuousAt.tendsto.comp he
  change Tendsto (fun n ↦ compactWindowProbe hB n z) atTop
    (𝓝 ((B.indicator (fun _ ↦ (1:ℝ≥0)) z : ℝ≥0):ℝ)) at h
  by_cases hz : z∈B
  · simpa only [Set.indicator_of_mem hz,NNReal.coe_one,Pi.one_apply] using h
  · simpa only [Set.indicator_of_notMem hz,NNReal.coe_zero] using h

end NHBandPoisson
