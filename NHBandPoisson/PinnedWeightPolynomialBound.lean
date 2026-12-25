module

public import NHBandPoisson.BoxIntervalPinnedWeightLocality

/-! The pinned weight comparison has a prefactor polynomial in the
bandwidth, uniformly for the two powers. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def pinnedWeightDecayConstant (C c : ℝ) : ℝ :=
  let P := 31500*(max 1 C)^3*Real.exp c
  let K := 2*(1+96/c)
  9*(144*P+512*P^4*K^4)*(P*K^8)

theorem pinnedWeightDecayConstant_pos (C : ℝ) {c : ℝ} (hc : 0<c) :
    0 < pinnedWeightDecayConstant C c := by
  have hM : 0<max 1 C := (by norm_num : 0<(1:ℝ)).trans_le (le_max_left ..)
  unfold pinnedWeightDecayConstant
  positivity

theorem pinnedWeightDecaySumBound_le_quadratic {W : ℕ} (hW : 0<W) {c : ℝ} (hc : 0<c) :
    pinnedWeightDecaySumBound W ((c/12)/W)≤(2*(1+96/c))*(W:ℝ)^2 := by
  have hW₁ : (1:ℝ)≤W := by exact_mod_cast hW
  have hW₀ : (0:ℝ)<W := by exact_mod_cast hW
  have hE : (((c/12)/(W:ℝ))/8)⁻¹=96*(W:ℝ)/c := by field_simp [hc.ne',hW₀.ne']; ring
  rw [pinnedWeightDecaySumBound,hE]
  have hW₂ : (W:ℝ)≤(W:ℝ)^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hW₁ hW₀.le
  calc
    _ = 2*(W:ℝ)+192*(W:ℝ)^2/c := by ring
    _ ≤ 2*(W:ℝ)^2+192*(W:ℝ)^2/c := by linarith
    _ = _ := by ring

theorem pinnedWeightLocalityPrefactor_le_polynomial {W k : ℕ} (hW : 0<W) (hk : k≤2)
    (C : ℝ) {c : ℝ} (hc : 0<c) :
    pinnedWeightLocalityPrefactor W k C c≤pinnedWeightDecayConstant C c*(W:ℝ)^636 := by
  let w : ℝ := W
  let P := 31500*(max 1 C)^3*Real.exp c
  let K := 2*(1+96/c)
  let L := pinnedWeightDecaySumBound W ((c/12)/W)
  have hw : 1≤w := by
    change (1:ℝ)≤(W:ℝ)
    exact_mod_cast hW
  have hw₀ : 0≤w := zero_le_one.trans hw
  have hP : 0≤P := by unfold P; positivity
  have hK : 0≤K := by unfold K; positivity
  have hL : 0≤L := zero_le_one.trans (one_le_pinnedWeightDecaySumBound hW (by positivity))
  have hL₂ : L≤K*w^2 := pinnedWeightDecaySumBound_le_quadratic hW hc
  have h₁ : (3*w)^k≤9*w^2 := (pow_le_pow_right₀ (by linarith : 1≤3*w) hk).trans_eq (by ring)
  have h₂ : 144*w^3*(P*w^122)≤144*P*w^496 := by
    calc
      _ = 144*P*w^125 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide)) (by positivity)
  have h₃ : 512*(P*w^122)^4*L^4≤512*P^4*K^4*w^496 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hL₂ 4) (by positivity)).trans_eq ?_
    ring
  have h₄ : P*w^122*L^8≤(P*K^8)*w^138 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hL₂ 8) (by positivity)).trans_eq ?_
    ring
  have hAdd : 144*w^3*(P*w^122)+512*(P*w^122)^4*L^4≤(144*P+512*P^4*K^4)*w^496 :=
    (add_le_add h₂ h₃).trans_eq (by ring)
  change (3*w)^k*(144*w^3*(P*w^122)+512*(P*w^122)^4*L^4)*(P*w^122*L^8) ≤
    9*(144*P+512*P^4*K^4)*(P*K^8)*w^636
  exact (mul_le_mul (mul_le_mul h₁ hAdd (by positivity) (by positivity)) h₄
    (by positivity) (by positivity)).trans_eq (by ring)

end NHBandPoisson
