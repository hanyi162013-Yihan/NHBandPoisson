module

public import NHBandPoisson.PoissonRatioSharpMeanBound
public import NHBandPoisson.PoissonRatioSharp

/-! Section 4.1. Law of large numbers in mean for the logarithm of the
block mass ratio. Both the chosen blocks and the bulk center may move. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

/-- The log ratio has mean absolute deviation at most `p τ + Cₚ` about
`τ/2`, uniformly in the source, destination, path length and bulk center. -/
theorem poisson_ratio_sharp_mean_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n,
      let τ := poissonColumnTime i j z
      let S := openColumnLogRatio i j z
      let μ := openMatrixLaw W n
      Integrable S μ ∧ (∫ X, |S X - τ/2| ∂μ) ≤ p*τ + C :=
  poisson_ratio_sharp_mean_bound_of_mgf (poisson_ratio_sharp_mgf hδ hδ') hp

set_option maxHeartbeats 800000 in
/-- When W and d/W diverge, the normalized log ratio converges in L¹
to one half. The open matrix laws and their dimensions may vary, and
the distance hypothesis itself guarantees at least two blocks eventually. -/
theorem poisson_ratio_sharp_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {α : Type*} {l : Filter α} {W n : α → ℕ} {z : α → ℂ}
    (i : ∀ k, Site (W k) (n k)) (j : ∀ k, Fin (n k))
    (hW : Tendsto W l atTop) (hn : ∀ᶠ k in l, n k ≤ W k ^ 2)
    (hz : ∀ᶠ k in l, z k ∈ bulk δ)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ) / W k) l atTop) :
    let τ k := poissonColumnTime (i k) (j k) (z k)
    let S k := openColumnLogRatio (i k) (j k) (z k)
    let μ k := openMatrixLaw (W k) (n k)
    (∀ᶠ k in l, Integrable (S k) (μ k)) ∧
    Tendsto (fun k ↦ ∫ X, |S k X / τ k - 1/2| ∂μ k) l (𝓝 0) ∧
    Tendsto (fun k ↦ (∫ X, S k X ∂μ k) / τ k) l (𝓝 (1/2)) := by
  intro τ S μ
  have hSize : ∀ᶠ k in l, 2 ≤ n k := by
    filter_upwards [hd.eventually_gt_atTop 0] with k hk
    have hpos : 0 < openBlockDistance (i k).1 (j k) := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
    unfold openBlockDistance at hpos
    omega
  have hτ : Tendsto τ l atTop := by
    refine tendsto_atTop_mono' l ?_ hd
    filter_upwards [hW.eventually_gt_atTop 0, hz] with k hw hk
    have hs := probeRatioScale_bounds (by positivity : (0:ℝ) < W k) hδ
      (show ‖z k‖^2 ∈ Icc (0:ℝ) (1-δ) from ⟨sq_nonneg _,hk⟩)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs.1 hs.2.2
  have hB (p : ℝ) (hp : p ∈ Ioc (0:ℝ) 1) :
      ∃ C > 0, ∀ᶠ k in l, Integrable (S k) (μ k) ∧
        (∫ X, |S k X - τ k/2| ∂μ k) ≤ p*τ k + C := by
    obtain ⟨C,hC,h⟩ := poisson_ratio_sharp_mean_bound hδ hδ' hp
    refine ⟨C,hC,?_⟩
    filter_upwards [hW.eventually h,hSize,hn,hz] with k hw h₂ hlen hbulk
    exact hw (n k) h₂ hlen (z k) hbulk (i k) (j k)
  have hi : ∀ᶠ k in l, Integrable (S k) (μ k) := by
    obtain ⟨_,_,h⟩ := hB 1 ⟨zero_lt_one,le_rfl⟩
    exact h.mono fun _ hk ↦ hk.1
  have hAbs : Tendsto (fun k ↦ ∫ X, |S k X / τ k - 1/2| ∂μ k) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let p := min 1 (ε/2)
    obtain ⟨C,hC,h⟩ := hB p ⟨lt_min zero_lt_one (half_pos hε),min_le_left _ _⟩
    filter_upwards [h, hτ.eventually_gt_atTop 0, hτ.eventually_gt_atTop (C / (ε/2))]
      with k hk ht hlarge
    have he (X : BandMatrix (W k) (n k)) :
        |S k X / τ k - 1/2| = |S k X - τ k/2| / τ k := by
      rw [show S k X / τ k - 1/2 = (S k X - τ k/2) / τ k by field_simp,
        abs_div, abs_of_pos ht]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    simp_rw [he,integral_div]
    refine (div_le_div_of_nonneg_right hk.2 ht.le).trans_lt ((div_lt_iff₀ ht).mpr ?_)
    have hC' := (div_lt_iff₀ (half_pos hε)).mp hlarge
    have hp : p ≤ ε/2 := min_le_right _ _
    linarith only [hC',mul_le_mul_of_nonneg_right hp ht.le]
  refine ⟨hi,hAbs,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hi,hAbs.eventually_lt_const hε] with k hk he
  rw [Real.dist_eq]
  have hEq : (∫ X, S k X / τ k - 1/2 ∂μ k) = (∫ X, S k X ∂μ k) / τ k - 1/2 := by
    rw [integral_sub (hk.div_const _) (integrable_const _), integral_div,
      integral_const, probReal_univ, one_smul]
  rw [← hEq]
  exact abs_integral_le_integral_abs.trans_lt he

end NHBandPoisson
