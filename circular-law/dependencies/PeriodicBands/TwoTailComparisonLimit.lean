module

public import PeriodicBands.NegativeTailRegularizationLimit

/-! # Removing regularization in an expectation comparison with two negative-log tails -/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem uniform_negative_tail_add (f g : ℝ → ℕ → ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n : ℕ in atTop, f δ n < ε)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n : ℕ in atTop, g δ n < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n : ℕ in atTop, f δ n + g δ n < ε := by
  intro ε hε
  obtain ⟨δf, hδf, hSmallF⟩ := hf (ε / 2) (by positivity)
  obtain ⟨δg, hδg, hSmallG⟩ := hg (ε / 2) (by positivity)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro δ hδ hCut
  filter_upwards [hSmallF δ hδ (hCut.trans (min_le_left _ _)),
    hSmallG δ hδ (hCut.trans (min_le_right _ _))] with n hnF hnG
  linarith

theorem two_tail_regularized_comparison_limit
    (f g : ℕ → ℝ) (regF regG : ℝ → ℕ → ℝ) (tailF tailG : ℝ → ℕ → ℝ)
    (hTailF : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n : ℕ in atTop, tailF δ n < ε)
    (hTailG : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n : ℕ in atTop, tailG δ n < ε)
    (hRegularized : ∀ η : ℝ, 0 < η → Tendsto (fun n => |regF η n - regG η n|) atTop (nhds 0))
    (hGapF : ∀ n : ℕ, ∀ δ η : ℝ, 0 < δ → δ ≤ Real.exp (-1) → 0 < η → η ≤ 1 →
      |regF η n - f n| ≤ 2 * tailF δ n + η ^ 2 / (2 * δ ^ 2))
    (hGapG : ∀ n : ℕ, ∀ δ η : ℝ, 0 < δ → δ ≤ Real.exp (-1) → 0 < η → η ≤ 1 →
      |regG η n - g n| ≤ 2 * tailG δ n + η ^ 2 / (2 * δ ^ 2)) :
    Tendsto (fun n => |f n - g n|) atTop (nhds 0) := by
  apply tendsto_zero_from_negative_log_tails (fun n => |f n - g n|)
    (fun δ n => tailF δ n + tailG δ n) (fun η n => |regF η n - regG η n|)
    (fun n => abs_nonneg _) (A := 2) (Real.exp_pos (-1))
    (uniform_negative_tail_add tailF tailG hTailF hTailG) hRegularized
  intro n δ η hδ hCut hη hη1
  have hF := hGapF n δ η hδ hCut hη hη1
  have hG := hGapG n δ η hδ hCut hη hη1
  have hTriangle : |f n - g n| ≤ |regF η n - f n| + |regF η n - regG η n| + |regG η n - g n| := by
    have h₁ := abs_sub_le (f n) (regF η n) (g n)
    have h₂ := abs_sub_le (regF η n) (regG η n) (g n)
    rw [abs_sub_comm (f n) (regF η n)] at h₁
    linarith
  nlinarith

end PeriodicBands
