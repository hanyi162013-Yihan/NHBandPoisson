module

public import NHBandPoisson.CrossoverCauchyPompeiuPolar
public import NHBandPoisson.CrossoverArcRestrictionKernel

/-! The Cauchy–Pompeiu identity for a compactly supported, real C¹
function. In polar coordinates the angular derivative integrates to
zero and the radial derivative integrates to the central value. -/

@[expose] public noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal Interval

namespace NHBandPoisson

theorem continuous_circleMap_origin_pair :
    Continuous (fun p : ℝ×ℝ ↦ circleMap 0 p.1 p.2) := by
  simp only [circleMap_zero]
  fun_prop

theorem exists_crossoverCauchyPompeiu_support {g : ℂ→ℂ} (hg : HasCompactSupport g) :
    ∃ R>0, ∀ z : ℂ, R≤‖z‖ → g z=0 ∧ fderiv ℝ g z=0 := by
  obtain ⟨S,hS⟩ := (hg.isBounded.union (hg.fderiv (𝕜:=ℝ)).isBounded).subset_closedBall (0:ℂ)
  let R := max 0 S+1
  refine ⟨R,by unfold R; positivity,?_⟩
  intro z hz
  have hn : z∉tsupport g ∪ tsupport (fderiv ℝ g) := by
    intro hm
    have hh : ‖z‖≤S := by simpa only [mem_closedBall,dist_zero_right] using hS hm
    have hRS : S<R := by unfold R; linarith [le_max_right (0:ℝ) S]
    exact (not_lt_of_ge hz) (hh.trans_lt hRS)
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ hn (Or.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn (Or.inr h))⟩

set_option maxHeartbeats 1100000 in
theorem integral_crossoverWirtingerBar_inv_center {g : ℂ→ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ z : ℂ,z⁻¹*crossoverWirtingerBar g z) = -(Real.pi:ℂ)*g 0 := by
  obtain ⟨R,hR,hSupport⟩ := exists_crossoverCauchyPompeiu_support hgc
  let D (p : ℝ×ℝ) := fderiv ℝ g (circleMap 0 p.1 p.2)
  let U (θ : ℝ) := circleMap 0 1 θ
  let F (p : ℝ×ℝ) := D p (U p.2)
  let G (p : ℝ×ℝ) := I*D p (U p.2*I)
  let A := Ioo (0:ℝ) R
  let B := Ioo (-Real.pi) Real.pi
  let S : Set (ℝ×ℝ) := A ×ˢ B
  have hD : Continuous D := (hg.continuous_fderiv one_ne_zero).comp continuous_circleMap_origin_pair
  have hU : Continuous U := continuous_circleMap _ _
  have hF : Continuous F := hD.clm_apply (hU.comp continuous_snd)
  have hG : Continuous G := continuous_const.mul (hD.clm_apply ((hU.comp continuous_snd).mul_const _))
  have hCompact : IsCompact (Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
  have hSub : S⊆Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hFI : IntegrableOn F S := (hF.continuousOn.integrableOn_compact hCompact).mono_set hSub
  have hGI : IntegrableOn G S := (hG.continuousOn.integrableOn_compact hCompact).mono_set hSub
  have hAS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hV : S⊆Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact prod_mono (fun _ h ↦ h.1) (Subset.rfl)
  have hP : MeasurableSet Complex.polarCoord.target := Complex.polarCoord.open_target.measurableSet
  let P (p : ℝ×ℝ) := p.1 • ((Complex.polarCoord.symm p)⁻¹*crossoverWirtingerBar g (Complex.polarCoord.symm p))
  have hPzero (p : ℝ×ℝ) (hp : p ∈ Complex.polarCoord.target \ S) : P p=0 := by
    have hpt : p∈Ioi (0:ℝ) ×ˢ B := by
      simpa only [Complex.polarCoord_target] using hp.1
    have hpR : R≤p.1 := le_of_not_gt fun h ↦ hp.2 ⟨⟨hpt.1,h⟩,hpt.2⟩
    have hNorm : ‖Complex.polarCoord.symm p‖=p.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hpt.1]
    unfold P crossoverWirtingerBar
    rw [(hSupport _ (hNorm ▸ hpR)).2]
    simp
  have hWith (p : ℝ×ℝ) (hp : p∈S) : P p=(F p+G p)/2 := by
    have hr : 0<p.1 := hp.1.1
    have h := crossoverWirtingerBar_circleMap_polar hg hr p.2
    change P p=(F p+G p)/2
    have hpForm : Complex.polarCoord.symm p=circleMap 0 p.1 p.2 := by
      obtain ⟨r,θ⟩ := p
      exact polarCoord_symm_eq_circleMap r θ
    unfold P
    rw [hpForm,Complex.real_smul,h]
    have hRD : deriv (fun a : ℝ ↦ g (circleMap 0 a p.2)) p.1=F p :=
      (((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt p.1
        (hasDerivAt_circleMap_zero_radius p.2 p.1)).deriv
    have hAD : deriv (fun θ : ℝ ↦ g (circleMap 0 p.1 θ)) p.2=(p.1:ℂ)*D p (U p.2*I) := by
      have hDeriv : deriv (fun θ : ℝ ↦ g (circleMap 0 p.1 θ)) p.2 =
          D p (circleMap 0 p.1 p.2*I) :=
        (((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt p.2
          (hasDerivAt_circleMap 0 p.1 p.2)).deriv
      rw [hDeriv,circleMap_origin_eq_mul,mul_assoc]
      change D p (p.1 • (U p.2*I))=(p.1:ℂ)*D p (U p.2*I)
      rw [map_smul,Complex.real_smul]
    rw [hRD,hAD]
    unfold G
    rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hFint : ∫ p in S,F p = -(2*(Real.pi:ℂ))*g 0 := by
    simp only [S, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hFI ⊢
    rw [integral_prod_symm _ hFI]
    have hLine (θ : ℝ) : (∫ r in A,F (r,θ))=-g 0 := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR.le]
      have hd (r : ℝ) (hr : r∈uIcc (0:ℝ) R) : HasDerivAt
          (fun a : ℝ ↦ g (circleMap 0 a θ)) (F (r,θ)) r :=
        ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r
          (hasDerivAt_circleMap_zero_radius θ r)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · have hCircle : R≤‖circleMap 0 R θ‖ := by rw [norm_circleMap_zero,abs_of_pos hR]
        rw [(hSupport _ hCircle).1,circleMap_zero_radius,zero_sub]
        rfl
      · exact (hF.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    simp_rw [hLine]
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),Complex.real_smul]
    push_cast
    ring
  have hGint : ∫ p in S,G p=0 := by
    simp only [S, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hGI ⊢
    rw [integral_prod _ hGI]
    have hLine (r : ℝ) (hr : r∈A) : (∫ θ in B,G (r,θ))=0 := by
      have hRe (θ : ℝ) : G (r,θ)=(I/(r:ℂ))*deriv (fun t : ℝ ↦ g (circleMap 0 r t)) θ := by
        have hd : deriv (fun t : ℝ ↦ g (circleMap 0 r t)) θ =
            D (r,θ) (circleMap 0 r θ*I) :=
          (((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
            (hasDerivAt_circleMap 0 r θ)).deriv
        rw [hd,circleMap_origin_eq_mul,mul_assoc]
        change G (r,θ)=(I/(r:ℂ))*D (r,θ) (r • (U θ*I))
        rw [map_smul,Complex.real_smul,← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.1.ne')]
      simp_rw [hRe]
      rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
        (show -Real.pi≤Real.pi by linarith [Real.pi_pos])]
      have hderiv (θ : ℝ) (_ : θ∈uIcc (-Real.pi) Real.pi) : HasDerivAt (fun t : ℝ ↦ g (circleMap 0 r t))
          (deriv (fun t : ℝ ↦ g (circleMap 0 r t)) θ) θ :=
        (((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
          (hasDerivAt_circleMap 0 r θ)).differentiableAt.hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
      · have hper := periodic_circleMap (0:ℂ) r (-Real.pi)
        rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hper
        rw [hper,sub_self,mul_zero]
      · have hDθ : Continuous (fun θ : ℝ ↦ deriv (fun t : ℝ ↦ g (circleMap 0 r t)) θ) := by
          have hd (θ : ℝ) : deriv (fun t : ℝ ↦ g (circleMap 0 r t)) θ =
              D (r,θ) (circleMap 0 r θ*I) :=
            (((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
              (hasDerivAt_circleMap 0 r θ)).deriv
          simp_rw [hd]
          exact (hD.comp (continuous_const.prodMk continuous_id)).clm_apply
            ((continuous_circleMap _ _).mul_const _)
        exact hDθ.intervalIntegrable _ _
    exact setIntegral_eq_zero_of_forall_eq_zero hLine
  calc
    _ = ∫ p in Complex.polarCoord.target,P p :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in S,P p :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hP.nullMeasurableSet hV (.of_forall hPzero)
    _ = ∫ p in S,(F p+G p)/2 := setIntegral_congr_fun hAS hWith
    _ = _ := by
      simp_rw [div_eq_mul_inv, integral_mul_const]
      rw [integral_add hFI hGI,hFint,hGint,add_zero]
      ring

theorem integral_crossoverWirtingerBar_inv_shift {g : ℂ→ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (w : ℂ) :
    (∫ z : ℂ,(z-w)⁻¹*crossoverWirtingerBar g z) = -(Real.pi:ℂ)*g w := by
  let h (z : ℂ) := g (z+w)
  have hSmooth : ContDiff ℝ 1 h := hg.comp (contDiff_id.add contDiff_const)
  have hCompact : HasCompactSupport h := hgc.comp_homeomorph (Homeomorph.addRight w)
  have hDeriv (z : ℂ) : fderiv ℝ h z=fderiv ℝ g (z+w) := by
    have hShift := (hasFDerivAt_id (𝕜:=ℝ) z).add_const w
    have hComp := ((hg.differentiable one_ne_zero (z+w)).hasFDerivAt.comp z hShift)
    exact hComp.fderiv.trans (ContinuousLinearMap.comp_id _)
  have hDbar (z : ℂ) : crossoverWirtingerBar h z=crossoverWirtingerBar g (z+w) := by
    unfold crossoverWirtingerBar
    rw [hDeriv]
  let f (z : ℂ) := (z-w)⁻¹*crossoverWirtingerBar g z
  have hMP := (measurePreserving_add_right (volume:Measure ℂ) w).integral_comp
    (Homeomorph.addRight w).isClosedEmbedding.measurableEmbedding f
  calc
    _ = ∫ z : ℂ,f (z+w) := hMP.symm
    _ = ∫ z : ℂ,z⁻¹*crossoverWirtingerBar h z := by simp [f, hDbar]
    _ = _ := by rw [integral_crossoverWirtingerBar_inv_center hSmooth hCompact]; simp [h]


theorem integrable_crossoverWirtingerBar_inv_shift {g : ℂ→ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (w : ℂ) :
    Integrable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar g z) := by
  obtain ⟨R,hR,hSupport⟩ := exists_crossoverCauchyPompeiu_support hgc
  have hCont := crossoverWirtingerBar_continuous hg
  obtain ⟨M,hM⟩ := (crossoverWirtingerBar_hasCompactSupport hgc).exists_bound_of_continuous hCont
  have hM₀ : 0≤M := (norm_nonneg _).trans (hM 0)
  let D := ball w (R+‖w‖)
  let f (z : ℂ) := (z-w)⁻¹*crossoverWirtingerBar g z
  have hF : Measurable f := ((measurable_id.sub measurable_const).inv).mul hCont.measurable
  refine ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  have hPoint (z : ℂ) : ENNReal.ofReal ‖f z‖=D.indicator (fun z ↦ ENNReal.ofReal ‖f z‖) z := by
    by_cases hz : z∈D
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hm : R+‖w‖≤‖z-w‖ := by
        exact le_of_not_gt (by simpa only [D,mem_ball,dist_eq_norm] using hz)
      have hN := norm_sub_le z w
      have hRz : R≤‖z‖ := by linarith
      have hD := (hSupport _ hRz).2
      simp [f,crossoverWirtingerBar,hD]
  have hInv : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z-w‖⁻¹)) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).norm.measurable.inv)
  calc
    _ = ∫⁻ z in D,ENNReal.ofReal ‖f z‖ := by
      rw [← lintegral_indicator (show MeasurableSet D from measurableSet_ball)]
      exact lintegral_congr hPoint
    _ ≤ ∫⁻ z in D,ENNReal.ofReal M*ENNReal.ofReal (‖z-w‖⁻¹) := by
      apply setLIntegral_mono (measurable_const.mul hInv)
      intro z hz
      change ENNReal.ofReal ‖f z‖ ≤ ENNReal.ofReal M*ENNReal.ofReal (‖z-w‖⁻¹)
      unfold f
      rw [norm_mul,norm_inv,← ENNReal.ofReal_mul hM₀,mul_comm M]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hM z) (by positivity))
    _ = ENNReal.ofReal (M*(2*Real.pi*(R+‖w‖))) := by
      rw [lintegral_const_mul _ hInv,lintegral_complex_disk_inv_dist,
        ← ENNReal.ofReal_mul hM₀]
    _ < ∞ := ENNReal.ofReal_lt_top

/-- The two evaluation points in the arc interpolation are zero and one. -/
theorem integral_crossoverWirtingerBar_inv_difference {g : ℂ→ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z) =
      (Real.pi:ℂ)*(g 1-g 0) := by
  have h₀ := integrable_crossoverWirtingerBar_inv_shift hg hgc 0
  have h₁ := integrable_crossoverWirtingerBar_inv_shift hg hgc 1
  simp only [sub_zero] at h₀
  simp_rw [sub_mul]
  rw [integral_sub h₀ h₁, integral_crossoverWirtingerBar_inv_center hg hgc,
    integral_crossoverWirtingerBar_inv_shift hg hgc]
  ring

end NHBandPoisson
