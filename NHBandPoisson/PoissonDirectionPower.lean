module

public import NHBandPoisson.PoissonDirectionRingMax
public import NHBandPoisson.PoissonDirectionOpenMax

/-! The two versions of (6.5) with a common margin and arbitrary
polynomial accuracy. No individual observation block is fixed
before taking the exceptional probability. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem direction_column_max {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n,
        matrixLaw W n {X | ∃ a,1-c < periodicColumnEnergy w (revisedCoreColumn X w i) a} ≤
          ENNReal.ofReal (1/(W:ℝ)^K) ∧
        openMatrixLaw W n {X | ∃ a,1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤
          ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨c,hc,hr⟩ := direction_ring_max_regularity hδ hδ'
  obtain ⟨d,hd,ho⟩ := direction_open_max_regularity hδ hδ'.le
  refine ⟨min c d,⟨lt_min hc.1 hd.1,(min_le_left _ _).trans hc.2⟩,fun K ↦ ?_⟩
  filter_upwards [hr K,ho K] with W h g n hn hn' w hw i
  constructor
  · refine (measure_mono ?_).trans (h n hn hn' w hw i)
    rintro X ⟨a,ha⟩
    exact ⟨a,(sub_le_sub_left (min_le_left c d) 1).trans_lt ha⟩
  · refine (measure_mono ?_).trans (g n hn hn' w hw i)
    rintro X ⟨a,ha⟩
    exact ⟨a,(sub_le_sub_left (min_le_right c d) 1).trans_lt ha⟩

theorem revisedCore_power_open : RevisedCorePowerOpen := by
  intro δ hδ hδ'
  obtain ⟨c,hc,h⟩ := direction_open_max_regularity hδ hδ'.le
  refine ⟨c,hc,fun K ↦ ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h K)
  refine ⟨M,?_⟩
  intro W n hm _ hn hn' w hw i a
  refine (measure_mono ?_).trans (hM W hm n hn hn' w hw i)
  exact fun X hX ↦ ⟨a,hX⟩

end NHBandPoisson

