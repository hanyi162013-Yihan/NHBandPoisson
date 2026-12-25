module

public import NHBandPoisson.PoissonCollarScale

/-! For one seam, the collar length is negligible already under
the weaker bandwidth hypothesis of Proposition 5.3. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

/-- The bandwidth condition for the comparison across a single seam. -/
def SingleCutBandwidthScale (W L : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ (W n:ℝ)^2*Real.log ((W n*L n:ℕ):ℝ)/((W n*L n:ℕ):ℝ)) atTop (𝓝 0)

theorem singleCutBandwidthScale_of_poisson {W L : ℕ → ℕ}
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    SingleCutBandwidthScale W L := by
  let N (n : ℕ) : ℝ := (W n*L n:ℕ)
  let G (n : ℕ) := Real.log (N n)
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hG : Tendsto G atTop atTop := Real.tendsto_log_atTop.comp hNr
  unfold SingleCutBandwidthScale
  refine squeeze_zero' ?_ ?_ (by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using h.pow 2)
  · filter_upwards [hG.eventually_ge_atTop 1] with n hn
    exact div_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans hn)) (Nat.cast_nonneg _)
  · filter_upwards [hG.eventually_ge_atTop 1] with n hn
    have hG₀ : 0≤G n := zero_le_one.trans hn
    have hPow : G n≤((G n)^((3:ℝ)/2))^2 := by
      rw [← Real.rpow_mul_natCast hG₀]
      calc
        _=(G n)^(1:ℝ) := (Real.rpow_one _).symm
        _≤_ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    change (W n:ℝ)^2*G n/N n≤((W n:ℝ)*(G n)^(3/2:ℝ)/Real.sqrt (N n))^2
    rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (sq_nonneg _)) (Nat.cast_nonneg _)

theorem singleCutBandwidthScale_widthLogRatio {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hScale : SingleCutBandwidthScale W L) :
    Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
  refine hScale.congr' (Eventually.of_forall fun n ↦ ?_)
  have hw : 0<(W n:ℝ) := by exact_mod_cast Nat.succ_le_iff.mp (hW n)
  have hℓ : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n from (by decide : 0<4).trans_le (hL n))
  push_cast
  field_simp [hw.ne',hℓ.ne']

theorem poissonCollarBlocks_singleCut_scale {a : ℝ} (ha : 0<a) (W L : ℕ → ℕ)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L) :
    let N (n : ℕ) := W n*L n
    let τ (n : ℕ) := poissonCollarBlocks a (W n) (N n)
    Tendsto τ atTop atTop ∧ Tendsto (fun n ↦ (τ n:ℝ)/(L n:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 2*τ n+2*τ n<L n := by
  intro N τ
  let logN (n : ℕ) := Real.log (N n:ℝ)
  have hlog : Tendsto logN atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hlog₁ : ∀ᶠ n in atTop, 1≤logN n := hlog.eventually_ge_atTop 1
  have hW₁ (n : ℕ) : (1:ℝ)≤W n := by exact_mod_cast hW n
  have hW₀ (n : ℕ) : 0<(W n:ℝ) := zero_lt_one.trans_le (hW₁ n)
  have hL₀ (n : ℕ) : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n from by have := hL n; omega)
  have hτLower (n : ℕ) : a*(W n:ℝ)*logN n≤(τ n:ℝ) :=
    (poissonCollarBlocks_log_le a (W n) (N n)).trans (by exact_mod_cast Nat.sub_le (τ n) 1)
  have hτTop : Tendsto τ atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [(hlog.const_mul_atTop ha).eventually_ge_atTop (m:ℝ),hlog₁] with n hm hn
    have hM : (m:ℝ)≤τ n := calc
      _≤a*logN n := hm
      _≤a*(W n:ℝ)*logN n := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hW₁ n)) (show 0≤a*logN n by positivity)]
      _≤_ := hτLower n
    exact_mod_cast hM
  have hτUpper : ∀ᶠ n in atTop, (τ n:ℝ)≤(a+2)*((W n:ℝ)*logN n) := by
    filter_upwards [hlog₁] with n hn
    exact poissonCollarBlocks_le_of_log_ge_one ha.le (hW n) hn
  have hRatio : Tendsto (fun n ↦ (τ n:ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (hL₀ n).le)
      ?_ (by simpa only [mul_zero] using hScale.const_mul (a+2))
    filter_upwards [hτUpper] with n hn
    have he : (a+2)*((W n:ℝ)*logN n)/(L n:ℝ)=
        (a+2)*((W n:ℝ)^2*Real.log ((W n*L n:ℕ):ℝ)/((W n*L n:ℕ):ℝ)) := by
      change _=(a+2)*((W n:ℝ)^2*logN n/(N n:ℝ))
      unfold N
      push_cast
      field_simp
    exact (div_le_div_of_nonneg_right hn (hL₀ n).le).trans_eq he
  refine ⟨hτTop,hRatio,?_⟩
  filter_upwards [(tendsto_order.mp hRatio).2 (1/4) (by norm_num)] with n hn
  have hlt := (div_lt_iff₀ (hL₀ n)).mp hn
  have h' : 2*(τ n:ℝ)+2*(τ n:ℝ)<(L n:ℝ) := by linarith
  exact_mod_cast h'

end NHBandPoisson
