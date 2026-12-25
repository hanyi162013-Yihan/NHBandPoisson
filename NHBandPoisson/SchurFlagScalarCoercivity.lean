module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The scalar Jensen gap gives quadratic control near zero and linear control at infinity. -/

@[expose] public noncomputable section

open Function Set

namespace NHBandPoisson

def schurScalarJensenGap (s : ℝ) : ℝ :=
  Real.log ((1 + 2 * Real.exp s)/3) - (2/3)*s

def schurScalarCoercivityConstant : ℝ :=
  Real.exp (-1) / (1 + 2*Real.exp 1)^2

theorem schurScalarCoercivityConstant_pos : 0 < schurScalarCoercivityConstant := by
  unfold schurScalarCoercivityConstant
  positivity

private theorem hasDerivAt_schurScalarJensenGap (s : ℝ) :
    HasDerivAt schurScalarJensenGap (2*Real.exp s/(1 + 2*Real.exp s) - 2/3) s := by
  have h := ((Real.hasDerivAt_exp s).const_mul (2:ℝ)).const_add 1
  have ht : ((1 + 2*Real.exp s)/3 : ℝ) ≠ 0 := by positivity
  have hL := (h.div_const 3).log ht
  have hh := hL.sub (hasDerivAt_const_mul (x := s) (2/3 : ℝ))
  have he : (2 * Real.exp s / 3) / ((1 + 2*Real.exp s)/3) =
      2*Real.exp s/(1 + 2*Real.exp s) := by
    have hE : 1 + 2*Real.exp s ≠ 0 := by positivity
    field_simp
  rw [he] at hh
  exact hh

private theorem hasDerivAt_deriv_schurScalarJensenGap (s : ℝ) :
    HasDerivAt (deriv schurScalarJensenGap) (2*Real.exp s/(1 + 2*Real.exp s)^2) s := by
  have hE : 1 + 2*Real.exp s ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp s).const_mul (2:ℝ)
  have hh := (h.div (h.const_add 1) hE).sub_const (2/3)
  convert hh using 1
  · funext x
    exact (hasDerivAt_schurScalarJensenGap x).deriv
  · apply congrArg (fun x : ℝ ↦ x / (1 + 2 * Real.exp s)^2)
    ring

private theorem convexOn_schurScalarJensenGap :
    ConvexOn ℝ univ schurScalarJensenGap := by
  apply convexOn_of_deriv2_nonneg' convex_univ
  · exact fun s _ ↦ (hasDerivAt_schurScalarJensenGap s).differentiableAt.differentiableWithinAt
  · exact fun s _ ↦ (hasDerivAt_deriv_schurScalarJensenGap s).differentiableAt.differentiableWithinAt
  · intro s _
    change 0 ≤ deriv (deriv schurScalarJensenGap) s
    rw [(hasDerivAt_deriv_schurScalarJensenGap s).deriv]
    positivity

private theorem schurScalarJensenGap_zero : schurScalarJensenGap 0 = 0 := by
  unfold schurScalarJensenGap
  norm_num

private theorem sq_mul_le_schurScalarJensenGap_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) :
    schurScalarCoercivityConstant * s^2 ≤ schurScalarJensenGap s := by
  let c := schurScalarCoercivityConstant
  let f := schurScalarJensenGap - (fun s : ℝ ↦ c*s^2)
  have h₁ (x : ℝ) : HasDerivAt f (deriv schurScalarJensenGap x - c*(2*x)) x := by
    simpa only [f,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,
      ← (hasDerivAt_schurScalarJensenGap x).deriv] using
      (hasDerivAt_schurScalarJensenGap x).sub (((hasDerivAt_id' x).pow 2).const_mul c)
  have h₂ (x : ℝ) :
      HasDerivAt (deriv f) (2*Real.exp x/(1 + 2*Real.exp x)^2 - c*2) x := by
    have h := (hasDerivAt_deriv_schurScalarJensenGap x).sub
      ((hasDerivAt_const_mul (x := x) (2:ℝ)).const_mul c)
    convert h using 1
    funext y
    exact (h₁ y).deriv
  have hConv : ConvexOn ℝ (Icc (-1) 1) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    · exact fun x _ ↦ (h₁ x).differentiableAt.differentiableWithinAt
    · exact fun x _ ↦ (h₂ x).differentiableAt.differentiableWithinAt
    · intro x hx
      change 0 ≤ deriv (deriv f) x
      rw [(h₂ x).deriv,sub_nonneg]
      have hl : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
      have hr : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
      change Real.exp (-1) / (1 + 2*Real.exp 1)^2 * 2 ≤ _
      rw [mul_comm,← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by gcongr)
        |>.trans (div_le_div_of_nonneg_right (by gcongr) (by positivity))
  have h0 : (0:ℝ) ∈ Icc (-1) 1 := by norm_num
  have h0val : f 0 = 0 := by simp [f,schurScalarJensenGap_zero]
  have h0deriv : deriv f 0 = 0 := by
    rw [(h₁ 0).deriv,(hasDerivAt_schurScalarJensenGap 0).deriv]
    norm_num
  have hsI : s ∈ Icc (-1) 1 := abs_le.mp hs
  have hMin : f 0 ≤ f s := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · have hL := hConv.slope_le_deriv hsI h0 h (h₁ 0).differentiableAt
      rw [h0deriv,slope_def_field] at hL
      exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ (sub_pos.mpr h)).mp hL)
    · exact le_rfl
    · have hR := hConv.deriv_le_slope h0 hsI h (h₁ 0).differentiableAt
      rw [h0deriv,slope_def_field] at hR
      exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr h)).mp hR)
  rw [h0val] at hMin
  exact sub_nonneg.mp hMin

theorem schurScalarCoercivityConstant_mul_min_le (s : ℝ) :
    schurScalarCoercivityConstant * min (s^2) |s| ≤ schurScalarJensenGap s := by
  by_cases hs : |s| ≤ 1
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) schurScalarCoercivityConstant_pos.le).trans
      (sq_mul_le_schurScalarJensenGap_of_abs_le_one hs)
  · have ham : 1 < |s| := lt_of_not_ge hs
    have ha : 0 < |s| := zero_lt_one.trans ham
    let t := |s|⁻¹
    let u : ℝ := if 0 ≤ s then 1 else -1
    have ht : 0 ≤ t := (inv_pos.mpr ha).le
    have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ ham.le
    have hu : |u| = 1 := by unfold u; split <;> norm_num
    have he : t*s = u := by
      by_cases hs₀ : 0 ≤ s
      · simp only [t,u,ite_eq_left hs₀,abs_of_nonneg hs₀]
        exact inv_mul_cancel₀ (abs_of_nonneg hs₀ ▸ ha).ne'
      · have hlt : s < 0 := lt_of_not_ge hs₀
        rw [show t = (-s)⁻¹ from congrArg Inv.inv (abs_of_neg hlt),
          show u = -1 from ite_eq_right hs₀,inv_neg]
        rw [neg_mul,inv_mul_cancel₀ hlt.ne]
    have hJ : schurScalarJensenGap ((1-t) • 0 + t • s) ≤
        (1-t) • schurScalarJensenGap 0 + t • schurScalarJensenGap s :=
      convexOn_schurScalarJensenGap.2 (mem_univ (0:ℝ)) (mem_univ s)
        (sub_nonneg.mpr ht₁) ht (by ring)
    simp only [smul_eq_mul,schurScalarJensenGap_zero,mul_zero,zero_add,he] at hJ
    have hU := sq_mul_le_schurScalarJensenGap_of_abs_le_one (show |u| ≤ 1 from hu.le)
    have hu₂ : u^2 = 1 := by rw [← sq_abs,hu,one_pow]
    rw [hu₂,mul_one] at hU
    have h := hU.trans hJ
    change schurScalarCoercivityConstant ≤ |s|⁻¹ * schurScalarJensenGap s at h
    rw [mul_comm,← div_eq_mul_inv] at h
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) schurScalarCoercivityConstant_pos.le).trans
      ((le_div_iff₀ ha).mp h)

end NHBandPoisson
