module

public import NHBandPoisson.CrossoverScalarDefectNormalizedMass

/-! A fixed factor per defect and per dropped site preserves
the vanishing of the normalized defect sum. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_crossoverScalarDefectMajorant_weighted_sum (W Q : ℕ → ℝ) (L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) {A δ c a ε B C H K : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ) ≤ A*W n)
    (hBulk : ∀ᶠ n in atTop, Q n ≤ 1-δ) (p : ℕ) :
    Tendsto (fun n ↦ (W n)^p*Real.exp (H*Real.sqrt (W n)) *
      ∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅,
        K^(D.card+1)*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a B C D.card)
      atTop (𝓝 0) := by
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  let a' := a/2
  have ha' : 0<a' := half_pos ha
  let d := a'*min (ε^2) ε
  have hd : 0<d := mul_pos ha' (lt_min (sq_pos_of_pos hε) hε)
  have hExp : ∀ᶠ n in atTop, K ≤ Real.exp (d*W n) := by
    filter_upwards [hW.eventually_ge_atTop (Real.log K/d)] with n hn
    rw [← Real.exp_log hK₀]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hd).mp hn |>.trans_eq (mul_comm _ _))
  have hBig := (tendsto_crossoverScalarDefectMajorant_sum W Q L hW (B := B) hA hδ hc ha' hε hC hH hAspect hBulk p).const_mul K
  simp only [mul_zero] at hBig
  let b := (min (δ/9) c)⁻¹
  let U (a : ℝ) := max 1 (2*(Real.exp B*(Real.sqrt (Real.pi/a)+2/a))^2/Real.pi)
  have hb : 0 ≤ b := inv_nonneg.mpr (le_min (by positivity) hc.le)
  have hU : U a ≤ U a' := by
    unfold U
    have hA₀ : a' ≤ a := by unfold a'; linarith only [ha]
    have h₁ := div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) ha' hA₀
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) ha' hA₀
    gcongr
  have hU₀ (s : ℝ) : 0≤U s := zero_le_one.trans (le_max_left _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBig ?_ ?_
  · filter_upwards [hW.eventually_ge_atTop 1,hBulk] with n hn hq
    have hw : 0 ≤ W n := zero_le_one.trans hn
    have hQ : 0 ≤ 1-Q n := hδ.le.trans (by linarith only [hq])
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro D _
    change 0≤K^(D.card+1)*(Real.exp (2*C*((L n:ℝ)/W n+(L n:ℝ)/Real.sqrt (W n)))*
      b^3*(3*(L n:ℝ)/(1-Q n))*Real.exp (2*B)*
        (b^3*U a*Real.exp (-a*min (ε^2) ε*W n))^D.card)
    positivity
  · filter_upwards [hW.eventually_ge_atTop 1,hBulk,hExp] with n hn hq hExp'
    have hw : 0 ≤ W n := zero_le_one.trans hn
    have hQ : 0 ≤ 1-Q n := hδ.le.trans (by linarith only [hq])
    let G := Real.exp (2*C*((L n:ℝ)/W n+(L n:ℝ)/Real.sqrt (W n)))*
      b^3*(3*(L n:ℝ)/(1-Q n))*Real.exp (2*B)
    have hG : 0≤G := by unfold G; positivity
    have ht : K*(b^3*U a*Real.exp (-a*min (ε^2) ε*W n)) ≤
        b^3*U a'*Real.exp (-a'*min (ε^2) ε*W n) := by
      calc
        _ ≤ Real.exp (d*W n)*(b^3*U a'*Real.exp (-a*min (ε^2) ε*W n)) := by gcongr
        _ = _ := by
          rw [mul_left_comm,← Real.exp_add]
          congr 2
          unfold d a'
          ring
    have hTerm (j : ℕ) :
        K^(j+1)*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a B C j ≤
          K*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a' B C j := by
      change K^(j+1)*(G*(b^3*U a*Real.exp (-a*min (ε^2) ε*W n))^j) ≤
        K*(G*(b^3*U a'*Real.exp (-a'*min (ε^2) ε*W n))^j)
      calc
        _ = K*(G*(K*(b^3*U a*Real.exp (-a*min (ε^2) ε*W n)))^j) := by rw [pow_succ,mul_pow]; ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ (W n)^p*Real.exp (H*Real.sqrt (W n))*
          ∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅,
            K*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a' B C D.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ ↦ hTerm D.card) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring

theorem tendsto_crossoverScalarDefectMajorant_width_weighted_sum (W Q : ℕ → ℝ) (L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) {A δ c a ε B C H K : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ) ≤ A*W n)
    (hBulk : ∀ᶠ n in atTop, Q n ≤ 1-δ) (p s : ℕ) :
    Tendsto (fun n ↦ (W n)^p*Real.exp (H*Real.sqrt (W n)) *
      ∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅,
        ((K*W n)^s)^(D.card+1)*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a B C D.card)
      atTop (𝓝 0) := by
  let a' := a/2
  have ha' : 0<a' := half_pos ha
  let d := a'*min (ε^2) ε
  have hd : 0<d := mul_pos ha' (lt_min (sq_pos_of_pos hε) hε)
  have hPower : Tendsto (fun n ↦ (K*W n)^s*Real.exp (-d*W n)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero s).comp
      (hW.const_mul_atTop hd)).const_mul ((K/d)^s)
    have hEq (w : ℝ) : (K/d)^s*((d*w)^s*Real.exp (-(d*w)))=(K*w)^s*Real.exp (-d*w) := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,div_mul_cancel₀ _ hd.ne',neg_mul]
    simpa only [Function.comp_apply,hEq,mul_zero] using h
  have hExp : ∀ᶠ n in atTop, (K*W n)^s≤Real.exp (d*W n) := by
    filter_upwards [hPower.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hn' : (K*W n)^s*Real.exp (-d*W n)≤1 := hn.le
    have h := mul_le_mul_of_nonneg_right hn' (Real.exp_nonneg (d*W n))
    rw [mul_assoc,← Real.exp_add,show -d*W n+d*W n=0 by ring,Real.exp_zero,mul_one,one_mul] at h
    exact h
  have hBig := (tendsto_crossoverScalarDefectMajorant_sum W Q L hW (B := B)
    hA hδ hc ha' hε hC hH hAspect hBulk (p+s)).const_mul (K^s)
  simp only [mul_zero] at hBig
  let b := (min (δ/9) c)⁻¹
  let U (a : ℝ) := max 1 (2*(Real.exp B*(Real.sqrt (Real.pi/a)+2/a))^2/Real.pi)
  have hb : 0 ≤ b := inv_nonneg.mpr (le_min (by positivity) hc.le)
  have hU : U a ≤ U a' := by
    unfold U
    have hA₀ : a' ≤ a := by unfold a'; linarith only [ha]
    have h₁ := div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) ha' hA₀
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) ha' hA₀
    gcongr
  have hU₀ (s : ℝ) : 0≤U s := zero_le_one.trans (le_max_left _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBig ?_ ?_
  · filter_upwards [hW.eventually_ge_atTop 1,hBulk] with n hn hq
    have hw : 0 ≤ W n := zero_le_one.trans hn
    have hQ : 0 ≤ 1-Q n := hδ.le.trans (by linarith only [hq])
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro D _
    change 0≤((K*W n)^s)^(D.card+1)*(Real.exp (2*C*((L n:ℝ)/W n+(L n:ℝ)/Real.sqrt (W n)))*
      b^3*(3*(L n:ℝ)/(1-Q n))*Real.exp (2*B)*
        (b^3*U a*Real.exp (-a*min (ε^2) ε*W n))^D.card)
    positivity
  · filter_upwards [hW.eventually_ge_atTop 1,hBulk,hExp] with n hn hq hExp'
    have hw : 0 ≤ W n := zero_le_one.trans hn
    have hQ : 0 ≤ 1-Q n := hδ.le.trans (by linarith only [hq])
    let G := Real.exp (2*C*((L n:ℝ)/W n+(L n:ℝ)/Real.sqrt (W n)))*
      b^3*(3*(L n:ℝ)/(1-Q n))*Real.exp (2*B)
    have hG : 0≤G := by unfold G; positivity
    have ht : (K*W n)^s*(b^3*U a*Real.exp (-a*min (ε^2) ε*W n)) ≤
        b^3*U a'*Real.exp (-a'*min (ε^2) ε*W n) := by
      calc
        _ ≤ Real.exp (d*W n)*(b^3*U a'*Real.exp (-a*min (ε^2) ε*W n)) := by gcongr
        _ = _ := by
          rw [mul_left_comm,← Real.exp_add]
          congr 2
          unfold d a'
          ring
    have hTerm (j : ℕ) :
        ((K*W n)^s)^(j+1)*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a B C j ≤
          (K*W n)^s*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a' B C j := by
      change ((K*W n)^s)^(j+1)*(G*(b^3*U a*Real.exp (-a*min (ε^2) ε*W n))^j) ≤
        (K*W n)^s*(G*(b^3*U a'*Real.exp (-a'*min (ε^2) ε*W n))^j)
      calc
        _ = (K*W n)^s*(G*((K*W n)^s*(b^3*U a*Real.exp (-a*min (ε^2) ε*W n)))^j) := by rw [pow_succ,mul_pow]; ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ (W n)^p*Real.exp (H*Real.sqrt (W n))*
          ∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅,
            (K*W n)^s*crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a' B C D.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ ↦ hTerm D.card) (by positivity)
      _ = _ := by rw [← Finset.mul_sum,mul_pow,pow_add]; ring

end NHBandPoisson
