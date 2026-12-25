module

public import NHBandPoisson.KernelThetaExponentialMoments
public import NHBandPoisson.GaussianRowWeightStability

/-! The terminal angular partition has controlled log slopes uniformly
over nonnegative weights of the two cofactor branches. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

def kernelThetaAffineMoment (k : ℕ) (a b u : ℝ) : ℝ :=
  ∫ θ, Real.exp (u * ((k + 2 : ℕ) : ℝ) * θ) * (θ * a + (1 - θ) * b) ∂kernelThetaLaw (k + 1)

theorem kernelThetaAffineMoment_lower (k : ℕ) {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    a / ((k + 2 : ℕ) : ℝ) + b / 2 ≤ kernelThetaAffineMoment k a b u := by
  let W : ℝ := (k + 2 : ℕ)
  let ν := kernelThetaLaw (k + 1)
  let F (θ : ℝ) := θ * a + (1 - θ) * b
  have hW : 2 ≤ W := by
    unfold W
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hA : Integrable F ν := integrable_kernelTheta_boundedContinuous _ (by unfold F; fun_prop)
  have hD : Integrable (fun θ ↦ Real.exp (u * W * θ) * F θ) ν :=
    integrable_kernelTheta_boundedContinuous _ (by unfold F; fun_prop)
  have hI : (∫ θ, θ ∂ν) = 1 / W := integral_kernelTheta_identity (k + 1)
  have hJ : (∫ θ, 1 - θ ∂ν) = 1 - 1 / W := by
    have hId : Integrable (fun θ : ℝ ↦ θ) ν := integrable_kernelTheta_boundedContinuous _ continuous_id
    rw [integral_sub (integrable_const (1 : ℝ)) hId, integral_const, hI]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hL : 1 / W ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hW
  have hM : ∀ᵐ θ ∂ν, F θ ≤ Real.exp (u * W * θ) * F θ := by
    filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
    exact le_mul_of_one_le_left (add_nonneg (mul_nonneg hθ.1 ha) (mul_nonneg (sub_nonneg.mpr hθ.2) hb))
      (Real.one_le_exp (by positivity [hθ.1] : 0 ≤ u * W * θ))
  calc
    _ ≤ a / W + (1 - 1 / W) * b :=
      add_le_add le_rfl (by linarith only [mul_le_mul_of_nonneg_right hL hb])
    _ = ∫ θ, F θ ∂ν := by
      unfold F
      rw [integral_add
        (integrable_kernelTheta_boundedContinuous _ (by fun_prop : Continuous (fun θ : ℝ ↦ θ * a)))
        (integrable_kernelTheta_boundedContinuous _ (by fun_prop : Continuous (fun θ : ℝ ↦ (1 - θ) * b))),
        integral_mul_const, integral_mul_const, hI, hJ]
      ring
    _ ≤ _ := integral_mono_ae hA hD hM

theorem abs_kernelThetaAffineMoment_sub_le (k : ℕ) {a b u v c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hu : u ≤ d) (hv : v ≤ d)
    (hGap : c * ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) - d * ((k + 2 : ℕ) : ℝ)) :
    |kernelThetaAffineMoment k a b u - kernelThetaAffineMoment k a b v| ≤
      |u - v| * ((a / ((k + 2 : ℕ) : ℝ)) * (2 / c ^ 3) + b / c ^ 2) := by
  let W : ℝ := (k + 2 : ℕ)
  let ν := kernelThetaLaw (k + 1)
  let F (θ : ℝ) := θ * a + (1 - θ) * b
  let G (w θ : ℝ) := Real.exp (w * W * θ) * F θ
  let L (j : ℕ) (θ : ℝ) := (W * θ) ^ j * Real.exp (d * W * θ)
  have hW : 0 < W := by unfold W; positivity
  have hG (w : ℝ) : Integrable (G w) ν := integrable_kernelTheta_boundedContinuous _ (by unfold G F; fun_prop)
  have hL (j : ℕ) : Integrable (L j) ν := integrable_kernelTheta_boundedContinuous _ (by unfold L; fun_prop)
  have hM : ∀ᵐ θ ∂ν,
      |G u θ - G v θ| ≤ |u - v| * ((a / W) * L 2 θ + b * L 1 θ) := by
    filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
    have hWθ : 0 ≤ W * θ := mul_nonneg hW.le hθ.1
    have huθ : (u - d) * (W * θ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hWθ
    have hvθ : (v - d) * (W * θ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hWθ
    have hExp := abs_exp_sub_exp_le_of_nonpos huθ hvθ
    have hE (w : ℝ) : Real.exp (w * W * θ) = Real.exp (d * W * θ) * Real.exp ((w - d) * (W * θ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hF : 0 ≤ F θ := add_nonneg (mul_nonneg hθ.1 ha) (mul_nonneg (sub_nonneg.mpr hθ.2) hb)
    have hFab : F θ ≤ θ * a + b :=
      add_le_add le_rfl (mul_le_of_le_one_left hb (by linarith only [hθ.1]))
    unfold G
    rw [hE u, hE v, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hF,
      abs_of_pos (Real.exp_pos _)]
    have he : (u - d) * (W * θ) - (v - d) * (W * θ) = (u - v) * (W * θ) := by ring
    rw [he, abs_mul, abs_of_nonneg hWθ] at hExp
    calc
      _ ≤ (Real.exp (d * W * θ) * (|u - v| * (W * θ))) * F θ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le) hF
      _ ≤ (Real.exp (d * W * θ) * (|u - v| * (W * θ))) * (θ * a + b) :=
        mul_le_mul_of_nonneg_left hFab (by positivity)
      _ = _ := by
        unfold L
        field_simp [hW.ne']
  have hA : |(∫ θ, G u θ ∂ν) - (∫ θ, G v θ ∂ν)| ≤
      ∫ θ, |G u θ - G v θ| ∂ν := by
    rw [← integral_sub (hG u) (hG v)]
    exact abs_integral_le_integral_abs
  have hI : Integrable (fun θ ↦ |u - v| * ((a / W) * L 2 θ + b * L 1 θ)) ν :=
    (((hL 2).const_mul _).add ((hL 1).const_mul _)).const_mul _
  have hBound := hA.trans (integral_mono_ae ((hG u).sub (hG v)).abs hI hM)
  rw [integral_const_mul,
    integral_add ((hL 2).const_mul (a / W)) ((hL 1).const_mul b), integral_const_mul, integral_const_mul] at hBound
  have h₂ : (∫ θ, L 2 θ ∂ν) ≤ 2 / c ^ 3 := by
    convert integral_kernelTheta_scaled_pow_exp_le k 2 hc hGap using 1
    norm_num
  have h₁ : (∫ θ, L 1 θ ∂ν) ≤ 1 / c ^ 2 := by
    convert integral_kernelTheta_scaled_pow_exp_le k 1 hc hGap using 1
    norm_num
  exact hBound.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg ha hW.le)) (mul_le_mul_of_nonneg_left h₁ hb)) (abs_nonneg _)).trans_eq
      (by ring))

theorem abs_log_kernelThetaAffineMoment_sub_le (k : ℕ) {a b u v c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) (hu : u ≤ d) (hv : v ≤ d)
    (hGap : c * ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) - d * ((k + 2 : ℕ) : ℝ)) :
    |Real.log (kernelThetaAffineMoment k a b u) - Real.log (kernelThetaAffineMoment k a b v)| ≤
      (2 / c ^ 3 + 2 / c ^ 2) * |u - v| := by
  let W : ℝ := (k + 2 : ℕ)
  let m := a / W + b / 2
  let A := kernelThetaAffineMoment k a b u
  let B := kernelThetaAffineMoment k a b v
  let C := 2 / c ^ 3 + 2 / c ^ 2
  have hW : 0 < W := by unfold W; positivity
  have hm : 0 < m := by unfold m; positivity
  have hA : m ≤ A := kernelThetaAffineMoment_lower k ha.le hb.le hu₀
  have hB : m ≤ B := kernelThetaAffineMoment_lower k ha.le hb.le hv₀
  have ha' : 0 ≤ a / W := div_nonneg ha.le hW.le
  have hBound : (a / W) * (2 / c ^ 3) + b / c ^ 2 ≤ C * m := by
    have h₁ : 0 ≤ (a / W) * (2 / c ^ 2) := by positivity
    have h₂ : 0 ≤ (b / 2) * (2 / c ^ 3) := by positivity
    calc
      _ ≤ (a / W) * (2 / c ^ 3) + b / c ^ 2 + ((a / W) * (2 / c ^ 2) + (b / 2) * (2 / c ^ 3)) :=
        le_add_of_nonneg_right (add_nonneg h₁ h₂)
      _ = _ := by unfold C m; ring
  have hAB : |A - B| ≤ (C * |u - v|) * m := by
    exact (abs_kernelThetaAffineMoment_sub_le k ha.le hb.le hc hu hv hGap).trans
      ((mul_le_mul_of_nonneg_left hBound (abs_nonneg _)).trans_eq (by ring))
  have hlog {s t : ℝ} (hs : m ≤ s) (ht : m ≤ t) :
      Real.log s - Real.log t ≤ |s - t| / m := by
    have hS := hm.trans_le hs
    have hT := hm.trans_le ht
    have h := Real.log_le_sub_one_of_pos (div_pos hS hT)
    rw [Real.log_div hS.ne' hT.ne'] at h
    calc
      _ ≤ s / t - 1 := h
      _ = (s - t) / t := by rw [sub_div, div_self hT.ne']
      _ ≤ |s - t| / t := div_le_div_of_nonneg_right (le_abs_self _) hT.le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hm ht
  have hAB' : |A - B| / m ≤ C * |u - v| := (div_le_iff₀ hm).mpr hAB
  change |Real.log A - Real.log B| ≤ C * |u - v|
  rw [abs_le]
  have hRev : Real.log B - Real.log A ≤ C * |u - v| := by
    exact (hlog hB hA).trans (by rw [abs_sub_comm B A]; exact hAB')
  exact ⟨by linarith only [hRev], (hlog hA hB).trans hAB'⟩

end NHBandPoisson
