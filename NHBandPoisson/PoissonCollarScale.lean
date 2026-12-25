module

public import NHBandPoisson.PoissonBoxScale

/-! The collars for the independent-path coupling are large enough for
resolvent comparison and occupy a vanishing fraction of each path. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

noncomputable def poissonCollarBlocks (a : ℝ) (W N : ℕ) : ℕ :=
  ⌈a*(W:ℝ)*Real.log (N:ℝ)⌉₊+1

theorem poissonCollarBlocks_pos (a : ℝ) (W N : ℕ) : 0 < poissonCollarBlocks a W N := by
  unfold poissonCollarBlocks
  omega

theorem poissonCollarBlocks_log_le (a : ℝ) (W N : ℕ) :
    a*(W:ℝ)*Real.log (N:ℝ) ≤ ((poissonCollarBlocks a W N-1:ℕ):ℝ) := by
  simp only [poissonCollarBlocks,Nat.add_sub_cancel]
  exact Nat.le_ceil _

theorem poissonCollarBlocks_le_of_log_ge_one {a : ℝ} (ha : 0≤a) {W N : ℕ}
    (hW : 1≤W) (hN : 1≤Real.log (N:ℝ)) :
    (poissonCollarBlocks a W N:ℝ)≤(a+2)*((W:ℝ)*Real.log (N:ℝ)) := by
  have hW' : (1:ℝ)≤W := by exact_mod_cast hW
  have hLog : 0≤Real.log (N:ℝ) := zero_le_one.trans hN
  have hPos : 0≤a*(W:ℝ)*Real.log (N:ℝ) :=
    mul_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hLog
  have hCeil := (Nat.ceil_lt_add_one hPos).le
  have hProd : 1≤(W:ℝ)*Real.log (N:ℝ) := one_le_mul_of_one_le_of_one_le hW' hN
  unfold poissonCollarBlocks
  push_cast
  nlinarith

set_option maxHeartbeats 850000 in
/-- All size hypotheses of the cut estimate eventually hold for the rounded
collars and the independent boxes under Theorem 1.4's bandwidth scale. -/
theorem poissonCollarBlocks_scale {a : ℝ} (ha : 0<a) (W L : ℕ → ℕ)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    let N (n : ℕ) := W n*L n
    let k (n : ℕ) := poissonPathBlocks (N n)
    let b (n : ℕ) := poissonCollarBlocks a (W n) (N n)
    Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ (b n:ℝ)/(k n:ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (k n:ℝ)/(L n:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0<k n ∧ 2*b n≤k n ∧ k n≤L n ∧ 2*b n+2*b n<L n := by
  intro N k b
  obtain ⟨hKN,hKL⟩ := poissonPathBlocks_scale_tendsto N W hN h
  let logN (n : ℕ) := Real.log (N n:ℝ)
  have hlog : Tendsto logN atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hlog₁ : ∀ᶠ n in atTop, 1≤logN n := hlog.eventually_ge_atTop 1
  have hNk (n : ℕ) : 4≤N n :=
    (hL n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_le_iff.mp (hW n)))
  have hk (n : ℕ) : 0<(k n:ℝ) := (poissonPathBlocks_scale_bounds (N n) (W n) (hNk n)).1
  have hW₁ (n : ℕ) : (1:ℝ)≤W n := by exact_mod_cast hW n
  have hB_lower (n : ℕ) : a*(W n:ℝ)*logN n≤(b n:ℝ) := by
    have hh := poissonCollarBlocks_log_le a (W n) (N n)
    exact hh.trans (by exact_mod_cast Nat.sub_le (b n) 1)
  have hB_top : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(hlog.const_mul_atTop ha).eventually_ge_atTop (m:ℝ), hlog₁] with n hm hn
    have hmR : (m:ℝ) ≤ (b n:ℝ) := by
      calc
        (m:ℝ) ≤ a*logN n := hm
        _ ≤ a*(W n:ℝ)*logN n := by nlinarith [mul_nonneg (sub_nonneg.mpr (hW₁ n)) (show 0≤a*logN n by positivity)]
        _ ≤ _ := hB_lower n
    exact_mod_cast hmR
  have hB_upper : ∀ᶠ n in atTop, (b n:ℝ)≤(a+2)*((W n:ℝ)*logN n) := by
    filter_upwards [hlog₁] with n hn
    have hPos : 0≤a*(W n:ℝ)*logN n := by positivity
    have hCeil := (Nat.ceil_lt_add_one hPos).le
    have hProd : 1≤(W n:ℝ)*logN n := one_le_mul_of_one_le_of_one_le (hW₁ n) hn
    change ((⌈a*(W n:ℝ)*logN n⌉₊+1:ℕ):ℝ)≤_
    push_cast
    nlinarith
  have hBk : Tendsto (fun n ↦ (b n:ℝ)/(k n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _ (by
      simpa only [mul_zero] using hKN.const_mul (a+2))
    filter_upwards [hB_upper] with n hn
    exact (div_le_div_of_nonneg_right hn (hk n).le).trans_eq (mul_div_assoc ..)
  have hLk : Tendsto (fun n ↦ (k n:ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _ hKL
    filter_upwards [hlog₁] with n hn
    have hWpos : 0<(W n:ℝ) := by linarith [hW₁ n]
    have hLpos : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n from (by decide : 0<4).trans_le (hL n))
    have he : (k n:ℝ)/(L n:ℝ) = (W n:ℝ)*(k n:ℝ)/(N n:ℝ) := by
      dsimp only [N]
      push_cast
      field_simp
    rw [he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hlogSq : 1≤logN n^2 := by nlinarith [sq_nonneg (logN n-1)]
    exact le_mul_of_one_le_right (by positivity) hlogSq
  refine ⟨hB_top,hBk,hLk,?_⟩
  filter_upwards [(tendsto_order.1 hBk).2 (1/8:ℝ) (by norm_num),
    (tendsto_order.1 hLk).2 (1:ℝ) zero_lt_one] with n hb₈ hk₁
  have hkN : 0<k n := by exact_mod_cast hk n
  have hLpos : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n from (by decide : 0<4).trans_le (hL n))
  have hbR := (div_lt_iff₀ (hk n)).mp hb₈
  have hkR := (div_lt_iff₀ hLpos).mp hk₁
  have hbNat : 8*b n<k n := by exact_mod_cast (show (8:ℝ)*(b n:ℝ)<(k n:ℝ) by linarith)
  have hkNat : k n<L n := by exact_mod_cast (show (k n:ℝ)<(L n:ℝ) by linarith)
  omega

end NHBandPoisson
