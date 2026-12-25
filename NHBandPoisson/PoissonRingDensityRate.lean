module

public import NHBandPoisson.BulkMeanDensityLimit
public import NHBandPoisson.PoissonCollarScale

/-! The finite-ring density approximates the limiting density along the
varying widths and ring lengths in Theorem 1.4. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem poissonWidthLog_div_ringBlocks_tendsto (W L : ℕ → ℕ)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  have h₁ := (poissonPathBlocks_scale_tendsto N W hN h).1
  have h₂ := (poissonCollarBlocks_scale (a := 1) zero_lt_one W L hW hL hN h).2.2.1
  have hp := h₁.mul h₂
  simp only [mul_zero] at hp
  refine hp.congr' (Eventually.of_forall fun n ↦ ?_)
  have hN₄ : 4≤N n := (hL n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_le_iff.mp (hW n)))
  have hk : 0<(k n:ℝ) := (poissonPathBlocks_scale_bounds (N n) (W n) hN₄).1
  have hL₀ : (L n:ℝ)≠0 := by
    exact_mod_cast (show 0<L n from (by decide : 0<4).trans_le (hL n)).ne'
  change ((W n:ℝ)*Real.log (N n:ℝ)/(k n:ℝ))*((k n:ℝ)/(L n:ℝ)) =
    (W n:ℝ)*Real.log (N n:ℝ)/(L n:ℝ)
  field_simp

set_option maxHeartbeats 900000 in
theorem ringDensityRate_tendsto_of_widthLogRatio {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (W L : ℕ → ℕ) (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hSmall : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ C*(W n:ℝ)^636*Real.exp (-c*(L n:ℝ)/(W n:ℝ))) atTop (𝓝 0) := by
  let N (n : ℕ) := W n*L n
  have hNr : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hTail : Tendsto (fun n ↦ C*(N n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hNr).const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity)) _ hTail
  filter_upwards [(tendsto_order.1 hSmall).2 (c/637) (by positivity)] with n hn
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hWR : 0<(W n:ℝ) := by exact_mod_cast hW₀
  have hLR : 0<(L n:ℝ) := by exact_mod_cast hL₀
  have hNR : 0<(N n:ℝ) := by exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hn' : (W n:ℝ)*Real.log (N n:ℝ) ≤ (c/637)*(L n:ℝ) :=
    (div_lt_iff₀ hLR).mp hn |>.le
  have hPower : Real.exp (-c*(L n:ℝ)/(W n:ℝ)) ≤ (N n:ℝ)^(-(637:ℝ)) := by
    rw [Real.rpow_def_of_pos hNR]
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hWR).mpr
    have hm := mul_le_mul_of_nonneg_left hn' (show 0≤(637:ℝ) by norm_num)
    linarith
  have hWN : (W n:ℝ)≤(N n:ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (W n) hL₀
  calc
    _ ≤ C*(N n:ℝ)^636*(N n:ℝ)^(-(637:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWR.le hWN 636) hC)
        hPower (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast (N n:ℝ) 636, ← Real.rpow_add hNR]
      norm_num [Real.rpow_neg_one]

theorem poisson_ringDensityRate_tendsto {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (W L : ℕ → ℕ) (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ C*(W n:ℝ)^636*Real.exp (-c*(L n:ℝ)/(W n:ℝ))) atTop (𝓝 0) :=
  ringDensityRate_tendsto_of_widthLogRatio hC hc W L hW hL hN
    (poissonWidthLog_div_ringBlocks_tendsto W L hW hL hN h)

theorem finiteRingDensity_tendstoUniformlyOn_of_widthLogRatio {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hWeak : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ z∈bulk δ,
      |(finiteRingDensity (W n) (L n) z).toReal-bulkMeanDensityLimit (W n) z|<ε := by
  intro ε hε
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  have hRateSmall := ringDensityRate_tendsto_of_widthLogRatio hC.le hc W L hW hL hN hWeak
  have hlog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [(tendsto_order.1 hWeak).2 1 zero_lt_one, hlog.eventually_ge_atTop 6,
    (tendsto_order.1 hRateSmall).2 ε hε] with n hn hlog₆ herr
  have hLR : 0<(L n:ℝ) := by
    exact_mod_cast (show 0<L n from (by decide : 0<4).trans_le (hL n))
  have hWR : 1≤(W n:ℝ) := by exact_mod_cast hW n
  have hL₆ : 6≤L n := by
    have hn' := (div_lt_iff₀ hLR).mp hn
    have hlog₀ : 0≤Real.log ((W n*L n:ℕ):ℝ) := by linarith
    have hProd := mul_le_mul_of_nonneg_right hWR hlog₀
    simp only [one_mul] at hProd
    have hL₆R : (6:ℝ)≤(L n:ℝ) := by linarith
    exact_mod_cast hL₆R
  intro z hz
  exact (hRate (W n) (Nat.succ_le_iff.mp (hW n)) (L n) hL₆ z hz).trans_lt herr

theorem poisson_finiteRingDensity_tendstoUniformlyOn {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ z∈bulk δ,
      |(finiteRingDensity (W n) (L n) z).toReal-bulkMeanDensityLimit (W n) z|<ε :=
  finiteRingDensity_tendstoUniformlyOn_of_widthLogRatio hδ hδ' W L hW hL hN
    (poissonWidthLog_div_ringBlocks_tendsto W L hW hL hN h)

end NHBandPoisson
