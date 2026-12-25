module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A bound on each fixed tube transfers to a probability limit
if the tube heights have uniformly vanishing tails. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measure_crossoverError_of_tube
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (H F : ∀ n, Ω n → ℝ) (hH : ∀ n, Measurable (H n)) (hF : ∀ n, Measurable (F n))
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
      ∀ᶠ n in atTop, μ n {x | B < H n x} ≤ ENNReal.ofReal ε)
    (hTube : ∀ B : ℝ, Tendsto
      (fun n ↦ ∫⁻ x, if H n x ≤ B then ENNReal.ofReal |F n x| else 0 ∂μ n) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ μ n {x | a ≤ |F n x|}) atTop (𝓝 0) := by
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases ht : ε = ⊤
  · simp only [ht, le_top, eventually_true]
  let d := ε.toReal / 2
  have hd : 0 < d := half_pos (ENNReal.toReal_pos hε.ne' ht)
  have hdε : ENNReal.ofReal d + ENNReal.ofReal d = ε := by
    rw [← ENNReal.ofReal_add hd.le hd.le, show d + d = ε.toReal by dsimp [d]; ring,
      ENNReal.ofReal_toReal ht]
  obtain ⟨B, hOut⟩ := hTail d hd
  let G (n : ℕ) (x : Ω n) := if H n x ≤ B then ENNReal.ofReal |F n x| else 0
  have hG (n : ℕ) : Measurable (G n) :=
    Measurable.ite (measurableSet_le (hH n) measurable_const)
      ((continuous_abs.measurable.comp (hF n)).ennreal_ofReal) measurable_const
  have hDiv : Tendsto (fun n ↦ (∫⁻ x, G n x ∂μ n) / ENNReal.ofReal a) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const (hTube B) (Or.inr ha₀)
  have hIn := ENNReal.tendsto_nhds_zero.1 hDiv (ENNReal.ofReal d) (ENNReal.ofReal_pos.mpr hd)
  filter_upwards [hOut, hIn] with n ho hi
  have hCover : {x | a ≤ |F n x|} ⊆ {x | B < H n x} ∪ {x | ENNReal.ofReal a ≤ G n x} := by
    intro x hx
    by_cases h : H n x ≤ B
    · right
      change ENNReal.ofReal a ≤ G n x
      unfold G
      rw [ite_eq_left h]
      exact ENNReal.ofReal_le_ofReal hx
    · exact Or.inl (lt_of_not_ge h)
  calc
    _ ≤ μ n {x | B < H n x} + μ n {x | ENNReal.ofReal a ≤ G n x} :=
      (measure_mono hCover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal d :=
      add_le_add ho ((meas_ge_le_lintegral_div (hG n).aemeasurable ha₀ ENNReal.ofReal_ne_top).trans hi)
    _ = _ := hdε

end NHBandPoisson
