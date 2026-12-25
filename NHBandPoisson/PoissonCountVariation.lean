module

public import NHBandPoisson.PoissonCountWasserstein

/-! Total variation of count laws is controlled by the Wasserstein
distance in Theorem 1.3. Any two different vectors of integer counts
are at least one unit apart in ℓ¹. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "V" => I → ℕ


/-- Supremum of differences of event probabilities, with values in
the extended nonnegative reals. All count events are measurable. -/
def countTotalVariation (μ ν : Measure V) : ℝ≥0∞ :=
  ⨆ S : Set V, (μ S - ν S) ⊔ (ν S - μ S)

theorem count_mismatch_cost {p : V × V} (hp : p.1 ≠ p.2) :
    1 ≤ crossoverCountTransportCost p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  apply ENNReal.one_le_ofReal.mpr
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j ↦ |(p.1 j:ℝ)-(p.2 j:ℝ)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  rcases hi.lt_or_gt with h|h
  · have h' : (p.1 i : ℝ)+1 ≤ p.2 i := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (neg_le_abs _)
  · have h' : (p.2 i : ℝ)+1 ≤ p.1 i := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (le_abs_self _)

theorem countTotalVariation_le_wasserstein (μ ν : Measure V) :
    countTotalVariation μ ν ≤ countWassersteinOne μ ν := by
  apply le_sInf
  rintro _ ⟨Γ,h₁,h₂,rfl⟩
  let D : Set (V × V) := {p | p.1 ≠ p.2}
  have hD : Γ D ≤ ∫⁻ p, crossoverCountTransportCost p ∂Γ := by
    rw [← lintegral_indicator_one (show MeasurableSet D from MeasurableSet.of_discrete)]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp]; exact count_mismatch_cost hp
    · rw [indicator_of_notMem hp]; exact bot_le
  refine le_trans (iSup_le fun S ↦ sup_le ?_ ?_) hD
  · rw [← h₁,← h₂,Measure.map_apply measurable_fst (show MeasurableSet S from MeasurableSet.of_discrete),
      Measure.map_apply measurable_snd (show MeasurableSet S from MeasurableSet.of_discrete),tsub_le_iff_right]
    refine (measure_mono ?_).trans (measure_union_le D _)
    intro p hp
    by_cases h : p.1 = p.2
    · exact Or.inr (show p.2 ∈ S by rw [← h]; exact hp)
    · exact Or.inl h
  · rw [← h₁,← h₂,Measure.map_apply measurable_fst (show MeasurableSet S from MeasurableSet.of_discrete),
      Measure.map_apply measurable_snd (show MeasurableSet S from MeasurableSet.of_discrete),tsub_le_iff_right]
    refine (measure_mono ?_).trans (measure_union_le D _)
    intro p hp
    by_cases h : p.1 = p.2
    · exact Or.inr (show p.1 ∈ S by rw [h]; exact hp)
    · exact Or.inl h


end NHBandPoisson

