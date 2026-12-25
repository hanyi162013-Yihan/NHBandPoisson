module

public import NHBandPoisson.GinibreWishartCenteredTrace

/-! The centered product trace has fixed moments at the square-root
length-to-width scale and bounded exponential moments at fixed tilt. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k W : ℕ} {J : Type*} [Fintype J]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem lintegral_exp_abs_ginibreWishartFieldCenteredTrace_le
    (hk : 0<k) (hW : 0<W) {a : ℝ} (ha : 0≤a) (hA : a≤(W:ℝ)/2) :
    (∫⁻ R : J → M, ENNReal.ofReal (Real.exp (a*|ginibreWishartFieldCenteredTrace R|))
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k))≤
        2*ENNReal.ofReal (Real.exp (2*(k:ℝ)*a^2*((Fintype.card J:ℝ)/W))) := by
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k)
  let F := ginibreWishartFieldCenteredTrace (J:=J) (k:=k)
  let f (t : ℝ) (R : J → M) := ENNReal.ofReal (Real.exp (t*F R))
  have hF (t : ℝ) : Measurable (f t) := (Real.measurable_exp.comp
    (measurable_ginibreWishartFieldCenteredTrace.const_mul t)).ennreal_ofReal
  let C := ENNReal.ofReal (Real.exp (2*(k:ℝ)*a^2*((Fintype.card J:ℝ)/W)))
  have hp : (∫⁻ R, f a R ∂μ)≤C :=
    lintegral_exp_ginibreWishartFieldCenteredTrace_le hk hW (by rwa [abs_of_nonneg ha])
  have hn : (∫⁻ R, f (-a) R ∂μ)≤C := by
    have h := lintegral_exp_ginibreWishartFieldCenteredTrace_le (J:=J) hk hW
      (a:=-a) (by rwa [abs_neg,abs_of_nonneg ha])
    simpa only [f,F,C,neg_sq] using h
  change (∫⁻ R, ENNReal.ofReal (Real.exp (a*|F R|)) ∂μ)≤_
  calc
    _ ≤ ∫⁻ R, f a R+f (-a) R ∂μ := by
      apply lintegral_mono
      intro R
      change ENNReal.ofReal (Real.exp (a*|F R|))≤f a R+f (-a) R
      by_cases h : 0≤F R
      · rw [abs_of_nonneg h]
        exact le_self_add
      · rw [abs_of_nonpos (le_of_not_ge h),mul_neg,← neg_mul]
        exact le_add_self
    _ = _ + _ := lintegral_add_left (hF a) _
    _ ≤ C+C := add_le_add hp hn
    _ = _ := (two_mul C).symm

theorem lintegral_pow_abs_ginibreWishartFieldCenteredTrace_le [Nonempty J]
    (hk : 0<k) (hW : 4≤W) (p : ℕ) :
    (∫⁻ R : J → M, ENNReal.ofReal (|ginibreWishartFieldCenteredTrace R|^p)
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k))≤
        (2*ENNReal.ofReal ((p.factorial:ℝ)*Real.exp (2*(k:ℝ))))*
          ENNReal.ofReal ((Real.sqrt ((Fintype.card J:ℝ)/W))^p) := by
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k)
  let F := ginibreWishartFieldCenteredTrace (J:=J) (k:=k)
  let h := (Fintype.card J:ℝ)/W
  let s := Real.sqrt h
  let u := s⁻¹
  have hW₀ : 0<W := by omega
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW₀
  have hW4 : (4:ℝ)≤W := by exact_mod_cast hW
  have hJ₀ : 0<(Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hJ₁ : (1:ℝ)≤Fintype.card J := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α:=J)))
  have hh : 0<h := div_pos hJ₀ hW'
  have hs : 0<s := Real.sqrt_pos.mpr hh
  have hu : 0≤u := (inv_pos.mpr hs).le
  have hScale : u^2*h=1 := by
    have he : s^2=h := Real.sq_sqrt hh.le
    unfold u
    rw [inv_pow,he,inv_mul_cancel₀ hh.ne']
  have hTilt : u≤(W:ℝ)/2 := by
    apply (sq_le_sq₀ hu (by positivity)).mp
    apply le_of_mul_le_mul_right _ hh
    rw [hScale]
    have h₁ : (W:ℝ)≤(W:ℝ)*(Fintype.card J:ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ₁ hW'.le
    have he : ((W:ℝ)/2)^2*h=((W:ℝ)*(Fintype.card J:ℝ))/4 := by
      unfold h
      field_simp
      norm_num
    rw [he]
    linarith only [hW4,h₁]
  let f (R : J → M) := ENNReal.ofReal (Real.exp (u*|F R|))
  have hF : Measurable F := measurable_ginibreWishartFieldCenteredTrace
  have hf : Measurable f := (Real.measurable_exp.comp ((continuous_abs.measurable.comp hF).const_mul u)).ennreal_ofReal
  have hM : (∫⁻ R, f R ∂μ)≤2*ENNReal.ofReal (Real.exp (2*(k:ℝ))) := by
    refine (lintegral_exp_abs_ginibreWishartFieldCenteredTrace_le hk hW₀ hu hTilt).trans_eq ?_
    rw [mul_assoc (2*(k:ℝ)),hScale,mul_one]
  let b := (p.factorial:ℝ)*s^p
  have hb : 0≤b := by unfold b; positivity
  calc
    _ ≤ ∫⁻ R, ENNReal.ofReal b*f R ∂μ := by
      apply lintegral_mono
      intro R
      change ENNReal.ofReal (|F R|^p)≤ENNReal.ofReal b*f R
      unfold f
      rw [← ENNReal.ofReal_mul hb]
      apply ENNReal.ofReal_le_ofReal
      have hP : (0:ℝ)<p.factorial := by exact_mod_cast Nat.factorial_pos p
      have hx : 0≤u*|F R| := mul_nonneg hu (abs_nonneg _)
      have hPow := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (u*|F R|) hx p) hb
      refine le_trans (le_of_eq ?_) hPow
      unfold b u
      rw [mul_pow,inv_pow]
      have hSP : 0<s^p := pow_pos hs _
      field_simp
    _ = ENNReal.ofReal b*(∫⁻ R, f R ∂μ) := lintegral_const_mul _ hf
    _ ≤ ENNReal.ofReal b*(2*ENNReal.ofReal (Real.exp (2*(k:ℝ)))) := mul_le_mul' le_rfl hM
    _ = _ := by
      unfold b
      rw [ENNReal.ofReal_mul (by positivity : 0≤(p.factorial:ℝ)),
        ENNReal.ofReal_mul (by positivity : 0≤(p.factorial:ℝ))]
      ac_rfl

end NHBandPoisson
