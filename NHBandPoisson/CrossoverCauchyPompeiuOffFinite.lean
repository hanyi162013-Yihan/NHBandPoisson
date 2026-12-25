module

public import NHBandPoisson.CrossoverCauchyPompeiuExceptional

/-! Cauchy–Pompeiu still holds across a finite singular set if the
weighted real derivative is absolutely integrable. -/

@[expose] public noncomputable section

open MeasureTheory Complex Set
open scoped ENNReal

namespace NHBandPoisson

theorem measurable_fderiv_crossoverCauchy_off_finite
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ) :
    Measurable (fderiv ℝ g) :=
  measurable_of_measurable_on_compl_finite S hS
    ((continuousOn_iff_continuous_domRestrict.mp
      (hg.continuousOn_fderiv_of_isOpen hS.isClosed.isOpen_compl le_rfl)).measurable)

private theorem integrableOn_crossoverCauchy_polar_derivative {g : ℂ→ℂ}
    (hMeas : Measurable (fderiv ℝ g))
    (hInt : Integrable (fun z : ℂ ↦ ‖z‖⁻¹*‖fderiv ℝ g z‖)) :
    IntegrableOn (fun p : ℝ×ℝ ↦ ‖fderiv ℝ g (circleMap 0 p.1 p.2)‖) Complex.polarCoord.target := by
  let F (z : ℂ) := ENNReal.ofReal (‖z‖⁻¹*‖fderiv ℝ g z‖)
  let G (p : ℝ×ℝ) := ‖fderiv ℝ g (circleMap 0 p.1 p.2)‖
  have hG : Measurable G := (hMeas.comp continuous_circleMap_origin_pair.measurable).norm
  have hTop : (∫⁻ z,F z)<∞ := (hasFiniteIntegral_iff_ofReal
    (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).mp hInt.hasFiniteIntegral
  refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)).mpr ?_⟩
  rw [← Complex.lintegral_comp_polarCoord_symm F] at hTop
  refine (setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet ?_).trans_lt hTop
  intro p hp
  have hP : p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
    simpa only [Complex.polarCoord_target] using hp
  have hp₀ : 0<p.1 := hP.1
  have he : Complex.polarCoord.symm p=circleMap 0 p.1 p.2 := by
    obtain ⟨x,y⟩ := p
    exact polarCoord_symm_eq_circleMap x y
  have hNorm : ‖Complex.polarCoord.symm p‖=p.1 := by
    rw [Complex.norm_polarCoord_symm,abs_of_pos hp₀]
  change ENNReal.ofReal (G p)=ENNReal.ofReal p.1*F (Complex.polarCoord.symm p)
  unfold G F
  rw [← ENNReal.ofReal_mul hp₀.le,hNorm,← mul_assoc,mul_inv_cancel₀ hp₀.ne',one_mul,he]

set_option maxHeartbeats 950000 in
theorem integral_crossoverWirtingerBar_inv_center_off_finite
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (h0 : (0:ℂ)∉S)
    (hg : ContDiffOn ℝ 1 g Sᶜ) (hgc : HasCompactSupport g)
    (hInt : Integrable (fun z : ℂ ↦ ‖z‖⁻¹*‖fderiv ℝ g z‖)) :
    (∫ z : ℂ,z⁻¹*crossoverWirtingerBar g z) = -(Real.pi:ℂ)*g 0 := by
  obtain ⟨R,hR,hZero⟩ := exists_crossoverCauchyPompeiu_support hgc
  let A := Ioo (0:ℝ) R
  let B := Ioo (-Real.pi) Real.pi
  let Q : Set (ℝ×ℝ) := A ×ˢ B
  let D (p : ℝ×ℝ) := fderiv ℝ g (circleMap 0 p.1 p.2)
  let U (θ : ℝ) := circleMap 0 1 θ
  let F (p : ℝ×ℝ) := D p (U p.2)
  let G (p : ℝ×ℝ) := I*D p (U p.2*I)
  have hMeas := measurable_fderiv_crossoverCauchy_off_finite hS hg
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hT : MeasurableSet Complex.polarCoord.target := Complex.polarCoord.open_target.measurableSet
  have hSub : Q⊆Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact prod_mono (fun _ h ↦ h.1) Subset.rfl
  have hD : Measurable D := hMeas.comp continuous_circleMap_origin_pair.measurable
  have hU : Continuous U := continuous_circleMap _ _
  have hEval : Continuous (fun p : (ℂ →L[ℝ] ℂ) × ℂ ↦ p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hF : Measurable F := hEval.measurable.comp (hD.prodMk (hU.measurable.comp measurable_snd))
  have hG : Measurable G := measurable_const.mul
    (hEval.measurable.comp (hD.prodMk ((hU.measurable.comp measurable_snd).mul_const _)))
  have hDom : IntegrableOn (fun p ↦ ‖D p‖) Q :=
    (integrableOn_crossoverCauchy_polar_derivative hMeas hInt).mono_set hSub
  have hUOne (θ : ℝ) : ‖U θ‖=1 := by simp [U,norm_circleMap_zero]
  have hFI : IntegrableOn F Q := hDom.mono' hF.aestronglyMeasurable (.of_forall fun p ↦ by
    simpa only [F,hUOne,mul_one] using (D p).le_opNorm (U p.2))
  have hGI : IntegrableOn G Q := hDom.mono' hG.aestronglyMeasurable (.of_forall fun p ↦ by
    simpa only [G,norm_mul,norm_I,one_mul,hUOne,mul_one] using (D p).le_opNorm (U p.2*I))
  let P (p : ℝ×ℝ) := p.1 • ((Complex.polarCoord.symm p)⁻¹*
    crossoverWirtingerBar g (Complex.polarCoord.symm p))
  have hOutside (p : ℝ×ℝ) (hp : p∈Complex.polarCoord.target \ Q) : P p=0 := by
    have hn : p∈Ioi (0:ℝ) ×ˢ B := by simpa only [Complex.polarCoord_target] using hp.1
    have hpR : R≤p.1 := le_of_not_gt fun h ↦ hp.2 ⟨⟨hn.1,h⟩,hn.2⟩
    have hNorm : ‖Complex.polarCoord.symm p‖=p.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hn.1]
    unfold P crossoverWirtingerBar
    rw [(hZero _ (hNorm ▸ hpR)).2]
    simp
  have hWith (p : ℝ×ℝ) (hp : p∈Q) : P p=(F p+G p)/2 := by
    have hC : Complex.polarCoord.symm p=circleMap 0 p.1 p.2 := by
      obtain ⟨r,θ⟩ := p
      exact polarCoord_symm_eq_circleMap r θ
    unfold P
    rw [hC,Complex.real_smul]
    exact crossoverWirtingerBar_circleMap_linear g hp.1.1 p.2
  have hRI : ∫ p in Q,F p=-(2*(Real.pi:ℂ))*g 0 := by
    simp only [Q,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hFI ⊢
    rw [integral_prod_symm _ hFI]
    have hLine := ae_integral_crossoverCauchy_radial_slice hS h0 hg hR
      (fun z hz ↦ (hZero z hz.ge).1)
    rw [integral_congr_ae hLine,integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),Complex.real_smul]
    push_cast
    ring
  have hAI : ∫ p in Q,G p=0 := by
    simp only [Q,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hGI ⊢
    rw [integral_prod _ hGI]
    have hLine := ae_integral_crossoverCauchy_angular_slice (R:=R) hS hg
    rw [integral_congr_ae hLine, integral_zero]
  calc
    _ = ∫ p in Complex.polarCoord.target,P p := (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in Q,P p := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hT.nullMeasurableSet hSub (.of_forall hOutside)
    _ = ∫ p in Q,(F p+G p)/2 := setIntegral_congr_fun hQ hWith
    _ = _ := by
      simp_rw [div_eq_mul_inv, integral_mul_const]
      rw [integral_add hFI hGI,hRI,hAI,add_zero]
      ring


theorem norm_crossoverWirtingerBar_le (g : ℂ→ℂ) (z : ℂ) :
    ‖crossoverWirtingerBar g z‖≤‖fderiv ℝ g z‖ := by
  let D := fderiv ℝ g z
  have h₁ : ‖D 1‖≤‖D‖ := by simpa only [norm_one,mul_one] using D.le_opNorm (1:ℂ)
  have hI : ‖D I‖≤‖D‖ := by simpa only [norm_I,mul_one] using D.le_opNorm I
  unfold crossoverWirtingerBar
  change ‖(D 1+I*D I)/2‖≤‖D‖
  rw [norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ ≤ ‖D 1‖+‖I*D I‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_mul,norm_I,one_mul]; linarith

theorem integrable_crossoverWirtingerBar_inv_shift_of_derivative
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ)
    (w : ℂ) (hInt : Integrable (fun z : ℂ ↦ ‖z-w‖⁻¹*‖fderiv ℝ g z‖)) :
    Integrable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar g z) := by
  have hD := measurable_fderiv_crossoverCauchy_off_finite hS hg
  have hApply (v : ℂ) : Measurable (fun z ↦ fderiv ℝ g z v) :=
    (continuous_id.clm_apply (continuous_const (y:=v))).measurable.comp hD
  have hBar : Measurable (crossoverWirtingerBar g) := by
    unfold crossoverWirtingerBar
    exact ((hApply 1).add (measurable_const.mul (hApply I))).div_const 2
  have hF : Measurable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar g z) :=
    ((measurable_id.sub measurable_const).inv).mul hBar
  apply hInt.mono' hF.aestronglyMeasurable
  filter_upwards [] with z
  rw [norm_mul,norm_inv]
  exact mul_le_mul_of_nonneg_left (norm_crossoverWirtingerBar_le g z) (by positivity)

theorem integral_crossoverWirtingerBar_inv_shift_off_finite
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ)
    (hgc : HasCompactSupport g) {w : ℂ} (hw : w∉S)
    (hInt : Integrable (fun z : ℂ ↦ ‖z-w‖⁻¹*‖fderiv ℝ g z‖)) :
    (∫ z : ℂ,(z-w)⁻¹*crossoverWirtingerBar g z) = -(Real.pi:ℂ)*g w := by
  let h (z : ℂ) := g (z+w)
  let E := (fun z : ℂ ↦ z+w) ⁻¹' S
  have hE : E.Finite := hS.preimage (fun x _ y _ h ↦ add_right_cancel h)
  have hE₀ : (0:ℂ)∉E := by simpa [E] using hw
  have hSmooth : ContDiffOn ℝ 1 h Eᶜ := hg.comp
    (contDiff_id.add contDiff_const).contDiffOn (fun _ hz ↦ hz)
  have hCompact : HasCompactSupport h := hgc.comp_homeomorph (Homeomorph.addRight w)
  let M : Measure ℂ := volume
  have hMP : MeasurePreserving (fun z : ℂ ↦ z+w) M M := measurePreserving_add_right _ _
  have hInt' : Integrable (fun z : ℂ ↦ ‖z‖⁻¹*‖fderiv ℝ h z‖) := by
    have hh := hMP.integrable_comp_of_integrable hInt
    convert hh using 1
    funext z
    simp only [h, fderiv_comp_add_right, Function.comp_apply, add_sub_cancel_right]
  have hDbar (z : ℂ) : crossoverWirtingerBar h z=crossoverWirtingerBar g (z+w) := by
    unfold crossoverWirtingerBar h
    rw [fderiv_comp_add_right]
  let f (z : ℂ) := (z-w)⁻¹*crossoverWirtingerBar g z
  have hShift := hMP.integral_comp (Homeomorph.addRight w).isClosedEmbedding.measurableEmbedding f
  calc
    _ = ∫ z : ℂ,f (z+w) := hShift.symm
    _ = ∫ z : ℂ,z⁻¹*crossoverWirtingerBar h z := by simp [f, hDbar]
    _ = _ := by
      rw [integral_crossoverWirtingerBar_inv_center_off_finite hE hE₀ hSmooth hCompact hInt']
      simp [h]

theorem integral_crossoverWirtingerBar_inv_difference_off_finite
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ)
    (hgc : HasCompactSupport g) (h₀ : (0:ℂ)∉S) (h₁ : (1:ℂ)∉S)
    (hInt₀ : Integrable (fun z : ℂ ↦ ‖z‖⁻¹*‖fderiv ℝ g z‖))
    (hInt₁ : Integrable (fun z : ℂ ↦ ‖z-1‖⁻¹*‖fderiv ℝ g z‖)) :
    (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z) =
      (Real.pi:ℂ)*(g 1-g 0) := by
  have hInt₀' : Integrable (fun z : ℂ ↦ ‖z-0‖⁻¹*‖fderiv ℝ g z‖) := by
    simpa only [sub_zero] using hInt₀
  have hI₀ := integrable_crossoverWirtingerBar_inv_shift_of_derivative hS hg 0 hInt₀'
  have hI₁ := integrable_crossoverWirtingerBar_inv_shift_of_derivative hS hg 1 hInt₁
  simp only [sub_zero] at hI₀
  simp_rw [sub_mul]
  rw [integral_sub hI₀ hI₁, integral_crossoverWirtingerBar_inv_center_off_finite hS h₀ hg hgc hInt₀,
    integral_crossoverWirtingerBar_inv_shift_off_finite hS hg hgc h₁ hInt₁]
  ring

end NHBandPoisson
