module

public import NHBandPoisson.PoissonCollarScale

/-! The finite-size errors in the Poisson approximation in terms of
the bandwidth ratio in Theorem 1.4. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def poissonBandwidthRatio (W N : ℕ) : ℝ :=
  (W:ℝ)*Real.log (N:ℝ)^(3/2:ℝ)/Real.sqrt (N:ℝ)

theorem poissonBandwidthRatio_nonneg (W : ℕ) {N : ℕ} (hN : 1≤N) :
    0≤poissonBandwidthRatio W N := by
  unfold poissonBandwidthRatio
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _))
    (Real.sqrt_nonneg _)

set_option maxHeartbeats 1000000 in
theorem poissonPathErrors_le_bandwidthRatio {a c R : ℝ} (ha : 0≤a) (hc : 0<c) (hR : 0≤R)
    {W N : ℕ} (hW : 1≤W) (hN : 4≤N) (hLog : 1≤Real.log (N:ℝ)) :
    let β := poissonBandwidthRatio W N
    let k := poissonPathBlocks N
    let h := poissonCollarBlocks a W N
    let q := (W:ℝ)*(k:ℝ)/(N:ℝ)
    let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*(N:ℝ))))
    (h:ℝ)/(k:ℝ)≤(a+2)*β ∧ q≤2*β ∧
      χ≤2*Real.sqrt (R/Real.sqrt c)*Real.sqrt (Real.sqrt β) ∧ (N:ℝ)⁻¹≤β := by
  intro β k h q χ
  let ℓ := Real.log (N:ℝ)
  have hℓ₁ : 1≤ℓ := hLog
  have hℓ₀ : 0≤ℓ := zero_le_one.trans hℓ₁
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN₀ : (0:ℝ)<N := zero_lt_one.trans_le hN₁
  have hW₁ : (1:ℝ)≤W := by exact_mod_cast hW
  have hβ : 0≤β := poissonBandwidthRatio_nonneg W (by omega)
  have hq : 0≤q := by unfold q; positivity
  obtain ⟨hk,h₁,h₂⟩ := poissonPathBlocks_scale_bounds N W hN
  have hCollar : (h:ℝ)/(k:ℝ)≤(a+2)*β := by
    have hh := poissonCollarBlocks_le_of_log_ge_one ha hW hLog
    calc
      _≤(a+2)*((W:ℝ)*ℓ)/(k:ℝ) := div_le_div_of_nonneg_right hh hk.le
      _=(a+2)*((W:ℝ)*ℓ/(k:ℝ)) := by rw [mul_div_assoc]
      _≤_ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hLogSq : 1≤ℓ^2 := one_le_pow₀ hℓ₁
  have hqLog : q*ℓ^2≤2*β := by
    change (W:ℝ)*(k:ℝ)*ℓ^2/(N:ℝ)≤2*β at h₂
    convert h₂ using 1
    unfold q
    ring
  have hqβ : q≤2*β := (le_mul_of_one_le_right hq hLogSq).trans hqLog
  have hL' : Real.log (2*(N:ℝ))≤2*ℓ := by
    rw [Real.log_mul (by norm_num) hN₀.ne']
    have h₂N : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
    linarith only [show Real.log 2≤ℓ from Real.log_le_log (by norm_num) h₂N]
  have hS₁ : Real.sqrt (2*q)*ℓ≤2*Real.sqrt β := by
    have he : Real.sqrt (2*q*ℓ^2)=Real.sqrt (2*q)*ℓ := by
      rw [Real.sqrt_mul (by positivity : 0≤2*q),Real.sqrt_sq hℓ₀]
    rw [← he,← show Real.sqrt 4*Real.sqrt β=2*Real.sqrt β by
      rw [show Real.sqrt 4=2 by
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    apply Real.sqrt_le_sqrt
    linarith only [hqLog]
  have hS : Real.sqrt (2*q)*Real.log (2*(N:ℝ))≤4*Real.sqrt β := by
    calc
      _≤Real.sqrt (2*q)*(2*ℓ) := mul_le_mul_of_nonneg_left hL' (Real.sqrt_nonneg _)
      _=2*(Real.sqrt (2*q)*ℓ) := by ring
      _≤_ := by linarith only [hS₁]
  have hχ : χ≤2*Real.sqrt (R/Real.sqrt c)*Real.sqrt (Real.sqrt β) := by
    unfold χ
    calc
      _≤Real.sqrt ((R/Real.sqrt c)*(4*Real.sqrt β)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hS (by positivity)
      _=_ := by
        rw [Real.sqrt_mul (by positivity : 0≤R/Real.sqrt c),Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
          show Real.sqrt 4=2 by
            rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
        ring
  have hSqrtN : Real.sqrt (N:ℝ)≤(N:ℝ) := (Real.sqrt_le_iff.mpr ⟨hN₀.le,by
    nlinarith only [mul_nonneg hN₀.le (sub_nonneg.mpr hN₁)]⟩)
  have hInv : (N:ℝ)⁻¹≤β := by
    calc
      _≤(Real.sqrt (N:ℝ))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hN₀) hSqrtN
      _=1/Real.sqrt (N:ℝ) := (one_div _).symm
      _≤_ := by
        unfold β poissonBandwidthRatio
        exact div_le_div_of_nonneg_right
          (one_le_mul_of_one_le_of_one_le hW₁ (Real.one_le_rpow hLog (by norm_num))) (by positivity)
  exact ⟨hCollar,hqβ,hχ,hInv⟩

set_option maxHeartbeats 1200000 in
/-- At the short path length, the finite reference-ring error is already
bounded by the requested inverse power once the bandwidth ratio is small. -/
theorem poisson_referenceDensity_exp_le_inv_power {α p : ℝ} (hα : 0<α) (hp : 0≤p)
    {W L : ℕ} (hW : 0<W) (hL : 0<L) :
    let N := W*L
    let k := poissonPathBlocks N
    4≤N → k≤L → (636+p)*poissonBandwidthRatio W N≤α →
      (W:ℝ)^636*Real.exp (-α*(L:ℝ)/W)≤(N:ℝ)^(-p) ∧
      (W:ℝ)^636*Real.exp (-α*(k:ℝ)/W)≤(N:ℝ)^(-p) := by
  intro N k hN hkL hRatio
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hW₀ : (0:ℝ)<W := by exact_mod_cast hW
  obtain ⟨hk,hScale,_⟩ := poissonPathBlocks_scale_bounds N W hN
  have hScale' : (W:ℝ)*Real.log (N:ℝ)≤poissonBandwidthRatio W N*(k:ℝ) :=
    (div_le_iff₀ hk).mp hScale
  have hCoeff : 0≤636+p := by linarith
  have hProduct : (636+p)*((W:ℝ)*Real.log (N:ℝ))≤α*(k:ℝ) :=
    (mul_le_mul_of_nonneg_left hScale' hCoeff).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hRatio hk.le)
  have hExp : Real.exp (-α*(k:ℝ)/W)≤(N:ℝ)^(-(636+p)) := by
    rw [Real.rpow_def_of_pos hN₀]
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hW₀).mpr
    linarith only [hProduct,show Real.log (N:ℝ)*(-(636+p))*(W:ℝ)=
      -((636+p)*((W:ℝ)*Real.log (N:ℝ))) by ring]
  have hWle : (W:ℝ)≤N := by
    change (W:ℝ)≤((W*L:ℕ):ℝ)
    exact_mod_cast Nat.le_mul_of_pos_right W hL
  have hShort : (W:ℝ)^636*Real.exp (-α*(k:ℝ)/W)≤(N:ℝ)^(-p) := by
    calc
      _≤(N:ℝ)^636*(N:ℝ)^(-(636+p)) :=
        mul_le_mul (pow_le_pow_left₀ hW₀.le hWle _) hExp (Real.exp_nonneg _) (by positivity)
      _=_ := by
        rw [← Real.rpow_natCast (N:ℝ) 636,← Real.rpow_add hN₀]
        congr 1
        push_cast
        ring
  refine ⟨?_,hShort⟩
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hShort
  have hLen : (k:ℝ)≤L := by exact_mod_cast hkL
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hLen (neg_nonpos.mpr hα.le)) hW₀.le

end NHBandPoisson
