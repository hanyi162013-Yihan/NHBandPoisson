module

public import NHBandPoisson.ComplexUnitDiskCoordinates
public import NHBandPoisson.GaussianBlockMassLaw
public import NHBandPoisson.KernelSphereLaw

/-! The complex first-coordinate density for a uniform direction on the
unit sphere. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem lintegral_gamma_natShape {G : ℝ → ℝ≥0∞} (k : ℕ) (hG : Measurable G) :
    (∫⁻ s, G s ∂gammaMeasure (k+1) 1)=((k.factorial:ℕ):ℝ≥0∞)⁻¹*
      ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s^k*Real.exp (-s))*G s := by
  have hPDF : Measurable (gammaPDF (k+1) 1) := ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  unfold gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hPDF hG,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have ha : ∀ᵐ s : ℝ ∂volume, s≠0 := by rw [ae_iff]; simp
  filter_upwards [ha] with s hs
  simp only [Pi.mul_apply]
  obtain hp | hn := lt_or_gt_of_ne (Ne.symm hs)
  · rw [indicator_of_mem (show s∈Ioi (0:ℝ) from hp),gammaPDF_natShape_one hp.le,mul_assoc]
  · rw [indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt_of_ge hn.le),gammaPDF_of_neg hn,zero_mul]

private theorem lintegral_Ioi_natPower_exp_neg (k : ℕ) :
    (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s^k*Real.exp (-s)))=(k.factorial:ℕ) := by
  letI : IsProbabilityMeasure (gammaMeasure (k+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have h := lintegral_gamma_natShape k (G := fun _ ↦ 1) measurable_const
  simp only [lintegral_const,measure_univ,mul_one] at h
  have hN : (k.factorial:ℝ≥0∞)≠0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  calc
    _ = (k.factorial:ℝ≥0∞)*((k.factorial:ℝ≥0∞)⁻¹*(∫⁻ s in Ioi (0:ℝ),
        ENNReal.ofReal (s^k*Real.exp (-s)))) := by
      rw [← mul_assoc,ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _),one_mul]
    _ = _ := by rw [← h,mul_one]

noncomputable def kernelSphereFirstDensity (k : ℕ) (w : ℂ) : ℝ≥0∞ :=
  (Metric.ball (0:ℂ) 1).indicator
    (fun v : ℂ ↦ ENNReal.ofReal (((k+1:ℕ):ℝ)/Real.pi*(1-‖v‖^2)^k)) w

theorem measurable_kernelSphereFirstDensity (k : ℕ) : Measurable (kernelSphereFirstDensity k) := by
  apply Measurable.indicator (by fun_prop) Metric.isOpen_ball.measurableSet

private theorem lintegral_firstCoordGaussianGamma (k : ℕ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, (∫⁻ s, F ((Real.sqrt (‖z‖^2+s))⁻¹ • z) ∂gammaMeasure (k+1) 1) ∂circularGaussian (1/2)) = ∫⁻ w, kernelSphereFirstDensity k w*F w := by
  let f (z : ℂ) (s : ℝ) := F ((Real.sqrt (‖z‖^2+s))⁻¹ • z)
  let K (p : ℂ × ℝ) := ENNReal.ofReal (Real.exp (-‖p.1‖^2))*
    ENNReal.ofReal (p.2^k*Real.exp (-p.2))*f p.1 p.2
  let A : ℝ≥0∞ := ENNReal.ofReal Real.pi⁻¹*((k.factorial:ℕ):ℝ≥0∞)⁻¹
  let B (w : ℂ) := (Metric.ball (0:ℂ) 1).indicator
    (fun v : ℂ ↦ ENNReal.ofReal ((1-‖v‖^2)^k)*F v) w
  have hf : Measurable (fun p : ℂ × ℝ ↦ f p.1 p.2) :=
    hF.comp (show Measurable (fun p : ℂ × ℝ ↦ (Real.sqrt (‖p.1‖^2+p.2))⁻¹ • p.1) by fun_prop)
  have hK : Measurable K := by unfold K; exact (by fun_prop : Measurable (fun p : ℂ × ℝ ↦
    ENNReal.ofReal (Real.exp (-‖p.1‖^2))*ENNReal.ofReal (p.2^k*Real.exp (-p.2)))).mul hf
  have hB : Measurable B := (Measurable.mul (by fun_prop) hF).indicator Metric.isOpen_ball.measurableSet
  letI : IsProbabilityMeasure (gammaMeasure (k+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have hZ : Measurable (fun z : ℂ ↦ ∫⁻ s, f z s ∂gammaMeasure (k+1) 1) := hf.lintegral_prod_right'
  have hRewrite :
      (∫⁻ z, (∫⁻ s, f z s ∂gammaMeasure (k+1) 1) ∂circularGaussian (1/2))=
        A*(∫⁻ z : ℂ, ∫⁻ s in Ioi (0:ℝ), K (z,s)) := by
    rw [circularGaussian_eq_withDensity (by norm_num : (1/2:ℝ≥0)≠0),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity _) hZ]
    have hKA : Measurable (fun z : ℂ ↦ ∫⁻ s in Ioi (0:ℝ), K (z,s)) := hK.lintegral_prod_right'
    rw [← lintegral_const_mul A hKA]
    refine lintegral_congr fun z ↦ ?_
    have hFz : Measurable (f z) := hf.comp (measurable_const.prodMk measurable_id)
    have hGz : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s^k*Real.exp (-s))*f z s) :=
      (by fun_prop : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s^k*Real.exp (-s)))).mul hFz
    simp only [Pi.mul_apply]
    rw [lintegral_gamma_natShape k hFz,circularGaussianDensity_half,
      ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
    unfold A K
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ hGz]
    ac_rfl
  change (∫⁻ z, (∫⁻ s, f z s ∂gammaMeasure (k+1) 1) ∂circularGaussian (1/2))=_
  rw [hRewrite,lintegral_complexMass_to_disk hK]
  have hDisk (h : ℝ) (hh : 0<h) (w : ℂ) :
      ENNReal.ofReal h*(Metric.ball (0:ℂ) 1).indicator
        (fun v : ℂ ↦ K (Real.sqrt h • v,h*(1-‖v‖^2))) w =
        ENNReal.ofReal (h^(k+1)*Real.exp (-h))*B w := by
    by_cases hw : w∈Metric.ball (0:ℂ) 1
    · have hw' : ‖w‖<1 := by simpa [Metric.mem_ball,dist_zero_right] using hw
      have hp : 0≤1-‖w‖^2 := by
        have hs := (sq_le_sq₀ (norm_nonneg w) (by norm_num : (0:ℝ)≤1)).mpr hw'.le
        exact sub_nonneg.mpr (by simpa only [one_pow] using hs)
      have hSq : ‖Real.sqrt h • w‖^2=h*‖w‖^2 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg h),mul_pow,Real.sq_sqrt hh.le]
      have ht : ‖Real.sqrt h • w‖^2+h*(1-‖w‖^2)=h := by rw [hSq]; ring
      have hs (v : ℂ) : (Real.sqrt h)⁻¹ • Real.sqrt h • v=v := by
        rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr hh).ne',one_smul]
      unfold B
      rw [indicator_of_mem hw,indicator_of_mem hw]
      unfold K f
      dsimp only
      rw [ht,hs,hSq,mul_pow]
      have he : -(h*‖w‖^2)+ -(h*(1-‖w‖^2))= -h := by ring
      rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hh.le _) (pow_nonneg hp _)),
        ENNReal.ofReal_mul (pow_nonneg hh.le _),ENNReal.ofReal_mul (pow_nonneg hh.le _)]
      have hExp := (ENNReal.ofReal_mul (Real.exp_nonneg (-(h*‖w‖^2)))
        (q := Real.exp (-(h*(1-‖w‖^2))))).symm
      rw [← Real.exp_add,he] at hExp
      rw [pow_succ h k,ENNReal.ofReal_mul (pow_nonneg hh.le _),mul_assoc]
      calc
        _ = ENNReal.ofReal (h^k)*ENNReal.ofReal h*
            (ENNReal.ofReal (Real.exp (-(h*‖w‖^2)))*ENNReal.ofReal (Real.exp (-(h*(1-‖w‖^2)))))*
            (ENNReal.ofReal ((1-‖w‖^2)^k)*F w) := by ac_rfl
        _ = _ := by rw [hExp]
    · simp [B,indicator_of_notMem hw]
  have hI :
      (∫⁻ h in Ioi (0:ℝ), ∫⁻ w : ℂ, ENNReal.ofReal h*(Metric.ball (0:ℂ) 1).indicator
        (fun v : ℂ ↦ K (Real.sqrt h • v,h*(1-‖v‖^2))) w)=
        ((k+1).factorial:ℝ≥0∞)*(∫⁻ w, B w) := by
    calc
      _ = ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (h^(k+1)*Real.exp (-h))*(∫⁻ w, B w) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with h hh
        simp_rw [hDisk h hh]
        exact lintegral_const_mul _ hB
      _ = _ := by rw [lintegral_mul_const _ (by fun_prop),lintegral_Ioi_natPower_exp_neg]
  rw [hI,← mul_assoc]
  have hA : A*((k+1).factorial:ℝ≥0∞) = ENNReal.ofReal (((k+1:ℕ):ℝ)/Real.pi) := by
    unfold A
    rw [Nat.factorial_succ,Nat.cast_mul,← mul_assoc]
    have hk : (k.factorial:ℝ≥0∞)≠0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    rw [show ENNReal.ofReal Real.pi⁻¹*(k.factorial:ℝ≥0∞)⁻¹*(k+1:ℕ)*(k.factorial:ℝ≥0∞)=
        (k.factorial:ℝ≥0∞)*(k.factorial:ℝ≥0∞)⁻¹*(ENNReal.ofReal Real.pi⁻¹*(k+1:ℕ)) by ac_rfl,
      ENNReal.mul_inv_cancel hk (ENNReal.natCast_ne_top _),one_mul,div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_comm]
  rw [hA,← lintegral_const_mul _ hB]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w∈Metric.ball (0:ℂ) 1
  · simp only [B,kernelSphereFirstDensity,indicator_of_mem hw,ENNReal.ofReal_mul (show
      0≤((k+1:ℕ):ℝ)/Real.pi from div_nonneg (Nat.cast_nonneg _) Real.pi_pos.le),mul_assoc]
  · simp [B,kernelSphereFirstDensity,indicator_of_notMem hw]


theorem lintegral_kernelSphere_firstCoordinate (k : ℕ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F (v 0) ∂kernelSphereLaw (Fin (k+2)))=∫⁻ w, kernelSphereFirstDensity k w*F w := by
  let μ := circularGaussian (1/2)
  let ν := Measure.pi (fun _ : Fin (k+1) ↦ μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) ↦ ℂ) 0
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (k+2) ↦ μ)) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove _ _
  let G (p : ℂ × (Fin (k+1) → ℂ)) :=
    F ((Real.sqrt (‖p.1‖^2+directionLengthSq p.2))⁻¹ • p.1)
  have hf : Measurable (fun p : ℂ × (Fin (k+1) → ℂ) ↦ (Real.sqrt (‖p.1‖^2+directionLengthSq p.2))⁻¹ • p.1) :=
    ((Real.continuous_sqrt.measurable.comp ((measurable_fst.norm.pow_const 2).add
      (continuous_directionLengthSq.measurable.comp measurable_snd))).inv.smul measurable_fst)
  have hG : Measurable G := hF.comp hf
  have hE (v : Fin (k+2) → ℂ) :
      F (normalizedGaussianDirection v 0)=G (e v) := by
    have he₁ : (e v).1=v 0 := rfl
    have he₂ (i : Fin (k+1)) : (e v).2 i=v i.succ := by
      change v ((0 : Fin (k+2)).succAbove i)=v i.succ
      rw [Fin.succAbove_zero]
    have hL : directionLengthSq v=‖(e v).1‖^2+directionLengthSq (e v).2 := by
      unfold directionLengthSq
      simp only [he₁,he₂,Fin.sum_univ_succ]
    unfold normalizedGaussianDirection G
    rw [Pi.smul_apply,hL,he₁]
    rfl
  have hF₀ : Measurable (fun v : Fin (k+2) → ℂ ↦ F (v 0)) := hF.comp (measurable_pi_apply _)
  rw [kernelSphereLaw,lintegral_map hF₀ measurable_normalizedGaussianDirection]
  change (∫⁻ v, F (normalizedGaussianDirection v 0) ∂Measure.pi (fun _ : Fin (k+2) ↦ μ))=_
  simp_rw [hE]
  rw [he.lintegral_comp hG,lintegral_prod _ hG.aemeasurable]
  refine Eq.trans (lintegral_congr (fun z ↦ ?_)) (lintegral_firstCoordGaussianGamma k hF)
  have hSection : Measurable (fun s : ℝ ↦ F ((Real.sqrt (‖z‖^2+s))⁻¹ • z)) := hF.comp (by fun_prop)
  exact lintegral_standardGaussianBlockMass k hSection

theorem kernelSphereLaw_map_firstCoordinate (k : ℕ) :
    (kernelSphereLaw (Fin (k+2))).map (fun v ↦ v 0) = volume.withDensity (kernelSphereFirstDensity k) := by
  ext S hS
  let F : ℂ → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS,lintegral_map hF (measurable_pi_apply 0)]
  change (∫⁻ v, F (v 0) ∂kernelSphereLaw (Fin (k+2))) = _
  rw [lintegral_kernelSphere_firstCoordinate k hF]
  change (∫⁻ w : ℂ, (kernelSphereFirstDensity k * F) w)=_
  rw [← lintegral_withDensity_eq_lintegral_mul _ (measurable_kernelSphereFirstDensity k) hF]
  exact lintegral_indicator_one hS

end NHBandPoisson
