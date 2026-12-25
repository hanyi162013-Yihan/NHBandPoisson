module

public import NHBandPoisson.PoissonDirectionLaws

/-! Uniform control of the exceptional direction event on the entire
ordinary path, including the physical endpoints. The fourth power allows
one further factor of the bandwidth in the two-endpoint comparison. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}


def DirectionOpenRegularity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c ∈ Ioc (0:ℝ) 1, ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
      ∀ i : Site W n, ∀ a : Fin n,
      openMatrixLaw W n {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤
        ENNReal.ofReal (B/(W:ℝ)^4)

def DirectionRingRegularity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c ∈ Ioc (0:ℝ) 1, ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
      ∀ L s : ℕ, ∀ h : s+n ≤ L, L ≤ W^2 →
        DirectionRegularOn (matrixLaw W L) (boxIntervalSiteEmbedding W s h) w c B

theorem direction_regularity_of_parts (ho : DirectionOpenRegularity)
    (hr : DirectionRingRegularity) : DirectionRegularity := by
  intro δ hδ hδ'
  obtain ⟨c,hc,B,hB,M,h⟩ := ho δ hδ hδ'
  obtain ⟨d,hd,C,hC,N,g⟩ := hr δ hδ hδ'
  refine ⟨min c d,lt_min hc.1 hd.1,(min_le_left _ _).trans hc.2,
    max B C,le_max_of_le_left hB,max M N,?_⟩
  intro W n hM hW hn hn' w hw
  constructor
  · intro i a _ _
    refine (measure_mono ?_).trans ((h W n ((le_max_left _ _).trans hM) hW hn hn' w hw i a).trans ?_)
    · exact fun X hX ↦ lt_of_le_of_lt (sub_le_sub_left (min_le_left c d) 1) hX
    · apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ (W:ℝ) := by exact_mod_cast hW
      exact (div_le_div_of_nonneg_left hB (by positivity : 0 < (W:ℝ)^3)
        (pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 4))).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro L s he hL i a ha ha'
    refine (measure_mono ?_).trans
      ((g W n ((le_max_right _ _).trans hM) hW hn hn' w hw L s he hL i a ha ha').trans ?_)
    · exact fun X hX ↦ lt_of_le_of_lt (sub_le_sub_left (min_le_right c d) 1) hX
    · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

end NHBandPoisson

