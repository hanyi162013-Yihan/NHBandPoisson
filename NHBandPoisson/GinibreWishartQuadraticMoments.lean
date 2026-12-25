module

public import NHBandPoisson.GinibreWishartQuadraticTail
public import NHBandPoisson.GaussianTailSquareMoment
public import NHBandPoisson.GinibreWishartCenteredTrace

/-! The clipped squared deviation of independent radial matrices has
an exponential moment on the length-to-width scale. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k W : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem isProbabilityMeasure_ginibreScaledWishartLaw_self (k W : ℕ) :
    IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W k) :=
  (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw W k)
    (measurable_const_smul ((W:ℝ)⁻¹)).aemeasurable).mpr inferInstance

theorem exists_integral_exp_ginibreWishartClippedDeviationSq_scaled_le (hk : 0<k) :
    ∃ C > (0:ℝ), ∀ {W : ℕ}, 0<W →
      let μ := ginibreScaledWishartLaw (W:ℝ) W k
      let f (R : M) := Real.exp (((W:ℝ)/128)*ginibreWishartClippedDeviationSq R)
      Integrable f μ ∧ (∫ R, f R ∂μ)≤C := by
  obtain ⟨C,hC,hGaussian⟩ := exists_integral_exp_sq_le_of_gaussianTail
    (c:=(1:ℝ)/64) (C:=4*(k:ℝ)^2) (x₀:=0) (by norm_num) le_rfl
  refine ⟨C,hC,?_⟩
  intro W hW μ f
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  let Y := ginibreWishartClippedDeviationSq (k:=k)
  let X (R : M) := Real.sqrt ((W:ℝ)*Y R)
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hX : Measurable X := Real.continuous_sqrt.measurable.comp
    (measurable_ginibreWishartClippedDeviationSq.const_mul _)
  have hX₀ (R : M) : 0≤X R := Real.sqrt_nonneg _
  have hY₀ (R : M) : 0≤Y R := ginibreWishartClippedDeviationSq_nonneg _
  have hXSq (R : M) : (X R)^2=(W:ℝ)*Y R := Real.sq_sqrt (mul_nonneg hW'.le (hY₀ R))
  have hTail (t : ℝ) (ht : 0≤t) : μ.real {R | t<X R}≤4*(k:ℝ)^2*Real.exp (-((1:ℝ)/64)*t^2) := by
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,Real.exp_zero,mul_one]
      have hk' : (1:ℝ)≤k := by exact_mod_cast Nat.succ_le_of_lt hk
      exact measureReal_le_one.trans (by nlinarith only [hk',sq_nonneg ((k:ℝ)-1)])
    have hE : {R : M | t<X R}={R : M | t^2/W<Y R} := by
      ext R
      simp only [Set.mem_ofPred_eq]
      rw [← sq_lt_sq₀ ht.le (hX₀ R),hXSq,div_lt_iff₀ hW',mul_comm (Y R) (W:ℝ)]
    rw [hE]
    have h := measure_ginibreWishartClippedDeviationSq_gt_le (k:=k) hW (t:=t^2/W) (by positivity)
    have he : -(W:ℝ)*(t^2/W)/64=-((1:ℝ)/64)*t^2 := by field_simp
    rw [he] at h
    change (μ {R : M | t^2/W<Y R}).toReal≤_
    rw [← ENNReal.toReal_ofReal (by positivity : 0≤4*(k:ℝ)^2*Real.exp (-((1:ℝ)/64)*t^2))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  obtain ⟨hI,hM⟩ := hGaussian μ hX.aemeasurable (ae_of_all _ hX₀) hTail
  have hEq (R : M) : f R=Real.exp ((((1:ℝ)/64)/2)*(X R)^2) := by
    unfold f
    rw [hXSq]
    congr 1
    ring
  rw [funext hEq]
  exact ⟨hI,hM⟩

theorem exists_lintegral_exp_ginibreWishartClippedDeviationSq_le (hk : 0<k) :
    ∃ C > (0:ℝ), ∀ {W : ℕ}, 0<W → ∀ {a : ℝ}, 0≤a → a≤(W:ℝ)/128 →
      (∫⁻ R : M, ENNReal.ofReal (Real.exp (a*ginibreWishartClippedDeviationSq R))
        ∂ginibreScaledWishartLaw (W:ℝ) W k)≤ENNReal.ofReal (Real.exp (C*a/W)) := by
  obtain ⟨C,hC,hE⟩ := exists_integral_exp_ginibreWishartClippedDeviationSq_scaled_le hk
  refine ⟨128*C,by positivity,?_⟩
  intro W hW a ha ha'
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  let Y := ginibreWishartClippedDeviationSq (k:=k)
  let f (t : ℝ) (R : M) := Real.exp (t*Y R)
  let b := (W:ℝ)/128
  let θ := a/b
  have hb : 0<b := by unfold b; positivity
  have hθ : 0≤θ := div_nonneg ha hb.le
  have hθ' : θ≤1 := (div_le_one hb).mpr ha'
  have hF (R : M) : f a R≤(1-θ)+θ*f b R := by
    have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (b*Y R))
      (sub_nonneg.mpr hθ') hθ (sub_add_cancel _ _)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
    have hA : θ*(b*Y R)=a*Y R := by
      unfold θ
      rw [← mul_assoc,div_mul_cancel₀ a hb.ne']
    rw [hA] at hc
    exact hc
  obtain ⟨hI,hM⟩ := hE hW
  have hDom : Integrable (fun R ↦ (1-θ)+θ*f b R) μ :=
    (integrable_const (1-θ)).add (hI.const_mul θ)
  have hI' : Integrable (f a) μ := hDom.mono' (Real.measurable_exp.comp
    (measurable_ginibreWishartClippedDeviationSq.const_mul _)).aestronglyMeasurable
    (ae_of_all _ fun R ↦ by simpa only [f,Real.norm_of_nonneg (Real.exp_nonneg _)] using hF R)
  change (∫⁻ R : M, ENNReal.ofReal (f a R) ∂μ)≤_
  rw [← ofReal_integral_eq_lintegral_ofReal hI' (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (integral_mono hI' hDom hF).trans ?_
  have hAdd : (∫ R, (1-θ)+θ*f b R ∂μ)=(∫ _ : M, (1-θ) ∂μ)+∫ R, θ*f b R ∂μ :=
    integral_add (integrable_const _) (hI.const_mul θ)
  rw [hAdd,integral_const_mul,integral_const,probReal_univ,one_smul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hθ)).trans ?_
  have he : θ*C=128*C*a/W := by
    unfold θ b
    ring
  rw [← he]
  exact (by linarith only [hθ] : (1-θ)+θ*C≤θ*C+1).trans (Real.add_one_le_exp _)

def ginibreWishartFieldClippedDeviationSq {J : Type*} [Fintype J] (R : J → M) : ℝ :=
  ∑ j, ginibreWishartClippedDeviationSq (R j)

theorem ginibreWishartFieldClippedDeviationSq_nonneg {J : Type*} [Fintype J] (R : J → M) :
    0≤ginibreWishartFieldClippedDeviationSq R :=
  Finset.sum_nonneg (fun _ _ ↦ ginibreWishartClippedDeviationSq_nonneg _)

theorem exists_lintegral_exp_ginibreWishartFieldClippedDeviationSq_le (hk : 0<k) :
    ∃ C > (0:ℝ), ∀ {J : Type*} [Fintype J] {W : ℕ}, 0<W →
      ∀ {a : ℝ}, 0≤a → a≤(W:ℝ)/128 →
        (∫⁻ R : J → M, ENNReal.ofReal (Real.exp (a*ginibreWishartFieldClippedDeviationSq R))
          ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤
            ENNReal.ofReal (Real.exp (C*a*((Fintype.card J:ℝ)/W))) := by
  obtain ⟨C,hC,hE⟩ := exists_lintegral_exp_ginibreWishartClippedDeviationSq_le hk
  refine ⟨C,hC,?_⟩
  intro J _ W hW a ha ha'
  unfold ginibreWishartFieldClippedDeviationSq
  rw [lintegral_exp_sum_ginibreWishartField measurable_ginibreWishartClippedDeviationSq]
  refine (pow_le_pow_left' (hE hW ha ha') _).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  congr 2
  ring

theorem exists_lintegral_pow_ginibreWishartFieldClippedDeviationSq_le (hk : 0<k) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ {J : Type*} [Fintype J] [Nonempty J] {W : ℕ}, 0<W →
      (∫⁻ R : J → M, ENNReal.ofReal (ginibreWishartFieldClippedDeviationSq R^p)
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤
          ENNReal.ofReal (C*((Fintype.card J:ℝ)/W)^p) := by
  obtain ⟨C,hC,hE⟩ := exists_lintegral_exp_ginibreWishartFieldClippedDeviationSq_le hk
  refine ⟨(p.factorial:ℝ)*128^p*Real.exp (C/128),by positivity,?_⟩
  intro J _ _ W hW
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)
  let F := ginibreWishartFieldClippedDeviationSq (J:=J) (k:=k)
  let h := (Fintype.card J:ℝ)/W
  let a := 1/(128*h)
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hN : (1:ℝ)≤Fintype.card J := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α:=J)))
  have hh : 0<h := div_pos (by linarith only [hN]) hW'
  have ha : 0≤a := by unfold a; positivity
  have ha' : a≤(W:ℝ)/128 := by
    apply (div_le_iff₀ (show 0<128*h by positivity)).2
    have he : (W:ℝ)/128*(128*h)=(Fintype.card J:ℝ) := by
      unfold h
      field_simp
    exact he ▸ hN
  let f (R : J → M) := ENNReal.ofReal (Real.exp (a*F R))
  have hF : Measurable F := Finset.measurable_fun_sum _ fun j _ ↦
    measurable_ginibreWishartClippedDeviationSq.comp (measurable_pi_apply j)
  have hf : Measurable f := (Real.measurable_exp.comp (hF.const_mul a)).ennreal_ofReal
  have hM : (∫⁻ R, f R ∂μ)≤ENNReal.ofReal (Real.exp (C/128)) := by
    refine (hE hW ha ha').trans_eq ?_
    have he : C*a*h=C/128 := by unfold a; field_simp
    rw [he]
  let b := (p.factorial:ℝ)*(128*h)^p
  have hb : 0≤b := by unfold b; positivity
  change (∫⁻ R, ENNReal.ofReal ((F R)^p) ∂μ)≤_
  calc
    _ ≤ ∫⁻ R, ENNReal.ofReal b*f R ∂μ := by
      apply lintegral_mono
      intro R
      change ENNReal.ofReal ((F R)^p)≤ENNReal.ofReal b*ENNReal.ofReal (Real.exp (a*F R))
      rw [← ENNReal.ofReal_mul hb]
      apply ENNReal.ofReal_le_ofReal
      have hP : (0:ℝ)<p.factorial := by exact_mod_cast Nat.factorial_pos p
      have hX : 0≤a*F R := mul_nonneg ha (ginibreWishartFieldClippedDeviationSq_nonneg R)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (a*F R) hX p) hb)
      unfold b a
      rw [one_div,mul_pow ((128*h)⁻¹) (F R) p,inv_pow]
      have hSP : 0<(128*h)^p := by positivity
      field_simp
    _ = ENNReal.ofReal b*(∫⁻ R, f R ∂μ) := lintegral_const_mul _ hf
    _ ≤ ENNReal.ofReal b*ENNReal.ofReal (Real.exp (C/128)) := mul_le_mul' le_rfl hM
    _ = _ := by
      rw [← ENNReal.ofReal_mul hb]
      unfold b
      rw [mul_pow]
      congr 1
      ring

end NHBandPoisson
