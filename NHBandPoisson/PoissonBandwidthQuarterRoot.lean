module

public import NHBandPoisson.PoissonBandwidthErrorBounds

/-! The inverse-size term and all path and density errors are bounded
by the fourth root of the ratio in the Poisson bandwidth hypothesis. -/

@[expose] public section

namespace NHBandPoisson

theorem roots_le_quarterRoot {x : ℝ} (h₀ : 0≤x) (h₁ : x≤1) :
    x≤Real.sqrt (Real.sqrt x) ∧ Real.sqrt x≤Real.sqrt (Real.sqrt x) ∧ Real.sqrt (Real.sqrt x)≤1 := by
  have hs : Real.sqrt x≤1 := (Real.sqrt_le_sqrt h₁).trans_eq Real.sqrt_one
  have hxs : x≤Real.sqrt x := by
    calc
      _=Real.sqrt x*Real.sqrt x := by rw [← pow_two,Real.sq_sqrt h₀]
      _≤_ := mul_le_of_le_one_right (Real.sqrt_nonneg _) hs
  have hs' := Real.sqrt_le_sqrt hxs
  exact ⟨hxs.trans hs',hs',(Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one⟩

theorem sqrt_sqrt_eq_rpow_quarter {x : ℝ} (h₀ : 0≤x) :
    Real.sqrt (Real.sqrt x)=x^(1/4:ℝ) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul h₀]
  norm_num

set_option maxHeartbeats 1100000 in
theorem poissonErrors_le_bandwidthQuarterRoot
    {a α c C A δ R T : ℝ} (ha : 0≤a) (hα : 0<α) (hc : 0<c) (hC : 0≤C) (hA : 0≤A)
    (hδ : 0<δ) (hR : 0≤R) (hT : 0≤T)
    {W L : ℕ} (hW : 0<W) (hL : 0<L) :
    let N := W*L
    let k := poissonPathBlocks N
    let h := poissonCollarBlocks a W N
    let β := poissonBandwidthRatio W N
    let γ := Real.sqrt (Real.sqrt β)
    let q := (W:ℝ)*(k:ℝ)/(N:ℝ)
    let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*(N:ℝ))))
    let η := (A*(W:ℝ)^636*(Real.exp (-α*(L:ℝ)/W)+2*Real.exp (-α*(k:ℝ)/W))+
      (992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (q/c)))/c
    let E := (3*A+(992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (2/c)))/c
    4≤N → 1≤Real.log (N:ℝ) → k≤L → β≤1 → (636+1)*β≤α →
      (h:ℝ)/(k:ℝ)≤(a+2)*γ ∧ q≤2*γ ∧ χ≤2*Real.sqrt (R/Real.sqrt c)*γ ∧
      (N:ℝ)⁻¹≤γ ∧ Real.sqrt (q/c)≤Real.sqrt (2/c)*γ ∧ η≤E*γ := by
  intro N k h β γ q χ η E hN hLog hkL hβ hαβ
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg W (by omega)
  obtain ⟨hβγ,hsγ,_⟩ := roots_le_quarterRoot hβ₀ hβ
  obtain ⟨hCol,hq,hχ,hNinv⟩ := poissonPathErrors_le_bandwidthRatio ha hc hR
    (Nat.succ_le_iff.mpr hW) hN hLog
  obtain ⟨hExpL,hExpk⟩ := poisson_referenceDensity_exp_le_inv_power hα (p:=1) zero_le_one hW hL
    hN hkL hαβ
  rw [Real.rpow_neg_one] at hExpL hExpk
  have hNγ := hNinv.trans hβγ
  have hqγ := hq.trans (mul_le_mul_of_nonneg_left hβγ (by norm_num : 0≤(2:ℝ)))
  have hS : Real.sqrt (q/c)≤Real.sqrt (2/c)*γ := by
    calc
      _≤Real.sqrt ((2*β)/c) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hq hc.le)
      _=Real.sqrt (2/c)*Real.sqrt β := by
        rw [show (2*β)/c=(2/c)*β by ring,Real.sqrt_mul (by positivity : 0≤2/c)]
      _≤_ := mul_le_mul_of_nonneg_left hsγ (Real.sqrt_nonneg _)
  refine ⟨hCol.trans (mul_le_mul_of_nonneg_left hβγ (by positivity)),hqγ,hχ,hNγ,hS,?_⟩
  let K := (992*Real.exp 24/3)*C*(8/δ)
  have hK : 0≤K := by unfold K; positivity
  let EL := (W:ℝ)^636*Real.exp (-α*(L:ℝ)/W)
  let Ek := (W:ℝ)^636*Real.exp (-α*(k:ℝ)/W)
  have hE₁ : A*(EL+2*Ek)≤3*A*γ := by
    have he : EL+2*Ek≤3*γ := by linarith only [hExpL.trans hNγ,hExpk.trans hNγ]
    exact (mul_le_mul_of_nonneg_left he hA).trans_eq (by ring)
  have hE₂ : K*(T*Real.sqrt (q/c))≤(K*(T*Real.sqrt (2/c)))*γ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hT) hK).trans_eq (by ring)
  calc
    η=(A*(EL+2*Ek)+K*(T*Real.sqrt (q/c)))/c := by
      unfold η EL Ek K
      ring
    _≤(3*A*γ+(K*(T*Real.sqrt (2/c)))*γ)/c :=
      div_le_div_of_nonneg_right (add_le_add hE₁ hE₂) hc.le
    _=E*γ := by unfold E K; ring

end NHBandPoisson
