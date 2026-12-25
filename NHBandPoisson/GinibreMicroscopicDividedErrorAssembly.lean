module

public import NHBandPoisson.GinibreMicroscopicDividedUnits

/-! The contour, chart-mass and deterministic calibration errors
combine in microscopic units. -/

@[expose] public noncomputable section

namespace NHBandPoisson

set_option maxHeartbeats 3500000 in
theorem norm_ginibreMicroscopicDividedError_le
    {k N : ℕ} (hN : 0<N) {W h B C D g t a : ℝ} {J Y P O : ℂ}
    (hW : 1≤W) (hh : 0≤h) (hh₁ : h≤1) (hWsmall : W⁻¹≤h)
    (hB : 0≤B) (hD : 0≤D)
    (hY : Y=(ginibreMicroscopicDividedScale k N:ℂ)*a*P)
    (hContour : ‖J-Y‖≤B*W⁻¹) (hRetained : ‖P-(t:ℂ)*O‖≤C*Real.sqrt h)
    (hMass : |t-1|≤D*h) (hCal : |a-1|≤g*h) (hg : 0≤g) (hO : ‖O‖≤1) :
    ‖J/(ginibreMicroscopicDividedScale k N:ℂ)-O‖≤
      (B*(Real.pi^k*∏ j : Fin k,(j.val.factorial:ℝ))+(1+g)*(C+D)+g)*Real.sqrt h := by
  let s := ginibreMicroscopicDividedScale k N
  let K := Real.pi^k*∏ j : Fin k,(j.val.factorial:ℝ)
  have hs : 0<s := ginibreMicroscopicDividedScale_pos k hN
  have hsC : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hK : 0<K := by unfold K; positivity
  have hInv : s⁻¹≤K := by
    have hN₁ : (1:ℝ)≤N := by exact_mod_cast hN
    unfold s ginibreMicroscopicDividedScale
    change ((N:ℝ)^(k+ginibreTriangularDimension k)/K)⁻¹≤K
    rw [inv_div]
    exact div_le_self hK.le (one_le_pow₀ hN₁)
  have hRoot : h≤Real.sqrt h := by
    have he : h*h≤h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh₁ hh
    exact Real.le_sqrt_of_sq_le (by simpa only [pow_two] using he)
  have hA : |a|≤1+g := by
    have h := (abs_add_le (a-1) (1:ℝ)).trans (add_le_add_left hCal |(1:ℝ)|)
    simp only [sub_add_cancel,abs_one] at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hh₁ hg])
  have hE : ‖P-O‖≤(C+D)*Real.sqrt h := by
    calc
      _ ≤ ‖P-(t:ℂ)*O‖+‖(t:ℂ)*O-O‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C*Real.sqrt h+D*h := by
        apply add_le_add hRetained
        rw [show (t:ℂ)*O-O=((t-1:ℝ):ℂ)*O by push_cast; ring,
          norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hO).trans hMass
      _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hRoot hD)
  have hC₀ : ‖J/(s:ℂ)-(a:ℂ)*P‖≤B*K*Real.sqrt h := by
    have he : Y/(s:ℂ)=(a:ℂ)*P := by
      rw [hY,show (s:ℂ)*(a:ℂ)*P=(a:ℂ)*P*(s:ℂ) by ring,mul_div_cancel_right₀ _ hsC]
    rw [← he,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le,div_eq_mul_inv]
    calc
      _ ≤ (B*W⁻¹)*K := mul_le_mul hContour hInv (inv_nonneg.mpr hs.le) (mul_nonneg hB (inv_nonneg.mpr (zero_le_one.trans hW)))
      _ ≤ _ := by
        rw [mul_right_comm B W⁻¹ K]
        exact mul_le_mul_of_nonneg_left (hWsmall.trans hRoot) (by positivity)
  have hC₁ : ‖(a:ℂ)*P-O‖≤((1+g)*(C+D)+g)*Real.sqrt h := by
    have he : (a:ℂ)*P-O=(a:ℂ)*(P-O)+((a:ℂ)-1)*O := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (1+g)*((C+D)*Real.sqrt h)+g*h := by
        apply add_le_add (mul_le_mul hA hE (norm_nonneg _) (by positivity))
        exact (mul_le_of_le_one_right (abs_nonneg _) hO).trans hCal
      _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRoot hg)).trans_eq (by ring)
  change ‖J/(s:ℂ)-O‖≤(B*K+(1+g)*(C+D)+g)*Real.sqrt h
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((a:ℂ)*P) _).trans
    ((add_le_add hC₀ hC₁).trans_eq (by ring))

end NHBandPoisson
