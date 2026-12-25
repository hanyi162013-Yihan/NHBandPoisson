module

public import NHBandPoisson.CrossoverArcRestrictionDiagonalArea
public import NHBandPoisson.CrossoverArcRestrictionTracePalmCriterion
public import NHBandPoisson.CrossoverArcBranchIntegrability

/-! Finite Gaussian root moments imply the actual sample trace
comparison throughout the interpolating disk. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Polynomial Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

set_option maxHeartbeats 1900000 in
theorem exists_crossoverArcRestrictionRootMoment_uniform_finite
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε σ : ℂ)
    {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ B C : ℝ≥0∞, B<∞ ∧ C<∞ ∧ ∀ s : ℂ,
      let R (A : M) := crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ)
      (∫⁻ A,(∑' u : R A,crossoverArcRestrictionRootSquareMark U V A H η ε s σ f u)
        ∂matrixLaw W l)≤B ∧
      (∫⁻ A,(∑' u : R A,crossoverArcRestrictionRootVelocityMark U V A H η ε s σ f u)
        ∂matrixLaw W l)≤C := by
  obtain ⟨r,hr,hZero⟩ := exists_crossoverCauchyPompeiu_support hfc
  obtain ⟨M₀,hM₀⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨M₁,hM₁⟩ := (crossoverWirtingerBar_hasCompactSupport hfc).exists_bound_of_continuous
    (crossoverWirtingerBar_continuous hf)
  let D := ball (0:ℂ) r
  let B₀ := ∑ j : I,‖ε*η j‖
  let C₀ := ∑ j : I,‖ε‖*(‖H j‖+r)*‖crossoverArcRestrictionWeightSlope U V j‖
  let S := ((6*(W:ℝ≥0))⁻¹)
  let K := ENNReal.ofReal (circularGaussianDensityReal S 0)
  let B := (Fintype.card I:ℝ≥0∞)*(K*ENNReal.ofReal ((B₀*M₀)^2)*volume D)
  let C := (Fintype.card I:ℝ≥0∞)*(K*ENNReal.ofReal (B₀*C₀*M₁)*volume D)
  have hB₀ : 0≤B₀ := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hVol : volume D<∞ := measure_ball_lt_top
  have hFin (c : ℝ) : (Fintype.card I:ℝ≥0∞)*(K*ENNReal.ofReal c*volume D)<∞ :=
    ENNReal.mul_lt_top (by simp only [ENNReal.natCast_lt_top]) (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hVol)
  refine ⟨B,C,hFin _,hFin _,?_⟩
  intro s R
  let T (x : M × ℂ) : ℂ × (M × (ℂ × ℂ)) := (x.2,(x.1,(s,σ)))
  have hT : Measurable T := measurable_snd.prodMk (measurable_fst.prodMk measurable_const)
  obtain ⟨hWgt,hVel⟩ := measurable_crossoverArcRestriction_joint_rootVelocities U V hVU H η ε
  let g (x : M × ℂ) := crossoverArcRestrictionRootSquareMark U V x.1 H η ε s σ f x.2
  let v (x : M × ℂ) := crossoverArcRestrictionRootVelocityMark U V x.1 H η ε s σ f x.2
  have hg : Measurable g := by
    unfold g crossoverArcRestrictionRootSquareMark
    exact (((hWgt.comp hT).mul (hf.continuous.measurable.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
  have hv : Measurable v := by
    unfold v crossoverArcRestrictionRootVelocityMark
    exact ((((hWgt.comp hT).mul (Complex.continuous_conj.measurable.comp (hVel.comp hT))).mul
      ((crossoverWirtingerBar_continuous hf).measurable.comp measurable_snd)).norm).ennreal_ofReal
  have hOutside (z : ℂ) (hz : z∉D) : f z=0 ∧ crossoverWirtingerBar f z=0 := by
    have hn : r≤‖z‖ := le_of_not_gt (fun h ↦ hz (by simpa only [D,mem_ball,dist_zero_right] using h))
    obtain ⟨h₀,h₁⟩ := hZero _ hn
    exact ⟨h₀,by simp [crossoverWirtingerBar,h₁]⟩
  have hu (u : ℂ) (h : u∈D) : ‖u‖≤r := (show ‖u‖<r by simpa only [D,mem_ball,dist_zero_right] using h).le
  constructor
  · refine lintegral_crossoverArcRestriction_rootSum_le_diagonalCharts hW U V hVU H η ε s σ
      measurableSet_ball g hg (fun x hx ↦ by simp [g,crossoverArcRestrictionRootSquareMark,(hOutside _ hx).1]) ?_
    intro A u i Y a p' hD hp hi hMax
    refine ((crossoverArcRestriction_diagonalMoment_marks_le U V hVU A H η ε s σ u f i (hu u hD)
      hp hi hMax).1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ (mul_nonneg hB₀ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hM₀ u) hB₀) 2
  · refine lintegral_crossoverArcRestriction_rootSum_le_diagonalCharts hW U V hVU H η ε s σ
      measurableSet_ball v hv (fun x hx ↦ by simp [v,crossoverArcRestrictionRootVelocityMark,(hOutside _ hx).2]) ?_
    intro A u i Y a p' hD hp hi hMax
    refine ((crossoverArcRestriction_diagonalMoment_marks_le U V hVU A H η ε s σ u f i (hu u hD)
      hp hi hMax).2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (hM₁ u) (mul_nonneg hB₀ hC₀)

set_option maxHeartbeats 3200000 in
theorem ae_crossoverArcRestrictionTrace_cutoff_Cauchy
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (hη : ∀ i∉V,η i=0)
    {ε : ℂ} (hε : ε≠0) (σ : ℂ) {J : ℝ} (hJ : 2≤J)
    {f χ : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχNorm : ∀ z,‖χ z‖≤1)
    (hOne : ∀ z,‖z‖≤J → χ z=1 ∧ crossoverWirtingerBar χ z=0)
    (hZero : ∀ z,2*J≤‖z‖ → χ z=0 ∧ crossoverWirtingerBar χ z=0)
    {Cχ : ℝ} (hCap : ∀ z,‖crossoverWirtingerBar χ z‖≤Cχ/J) :
    ∀ᵐ A ∂matrixLaw W l,
      let a := crossoverArcRestrictionTrace U V A H η ε σ f
      let g : ℂ→ℂ := χ*a
      MemLp g 2 (volume : Measure ℂ) ∧
        Integrable (fun z : ℂ ↦ z⁻¹*crossoverWirtingerBar g z) ∧
        Integrable (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar g z) ∧
        (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z)=(Real.pi:ℂ)*(a 1-a 0) := by
  obtain ⟨B,C,hB,hC,hBound⟩ := exists_crossoverArcRestrictionRootMoment_uniform_finite hW U V hVU H η ε σ hf hfc
  obtain ⟨hBm,hVm⟩ := measurable_crossoverArcRestriction_joint_rootMomentSums U V hVU H η ε σ hf
  let μ := volume.restrict (ball (0:ℂ) (2*J))
  let ν := matrixLaw W l
  let E : Set (M × ℂ) := Prod.snd ⁻¹' ball (0:ℂ) (2*J)
  have hRestr : (ν.prod volume).restrict E=ν.prod μ := by
    have he : E=(univ:Set M) ×ˢ ball (0:ℂ) (2*J) := by ext x; simp [E]
    rw [he,← Measure.prod_restrict,Measure.restrict_univ]
  apply ae_crossoverArcRestrictionTrace_cutoff_Cauchy_of_palmMoments hW U V hVU H η hη hε σ hJ
    hf hfc hχ hχc hχNorm hOne hZero hCap
  · change (∫⁻ x, _ ∂(ν.prod volume).restrict E)<∞
    rw [hRestr,lintegral_prod_symm _ hBm.aemeasurable]
    exact (lintegral_mono (fun s ↦ (hBound s).1)).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hB (by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top))
  · intro w _
    let K (z : ℂ) := ENNReal.ofReal ‖z-w‖⁻¹
    have hK : Measurable K := ((measurable_id.sub measurable_const).norm.inv).ennreal_ofReal
    have hK₀ : (∫⁻ z,K z ∂μ)<∞ := by
      have hI : IntegrableOn (fun z : ℂ ↦ ‖z-w‖⁻¹) (ball (0:ℂ) (2*J)) := by
        have h := integrableOn_crossoverArc_dist_rpow w (2*J+‖w‖) 1 (by norm_num)
        simp only [Real.rpow_neg_one] at h
        apply h.mono_set
        intro z hz
        have hz' : ‖z‖<2*J := by simpa only [mem_ball,dist_zero_right] using hz
        rw [mem_ball,dist_eq_norm]
        exact (norm_sub_le z w).trans_lt (add_lt_add_left hz' _)
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).mp hI.hasFiniteIntegral
    let V₀ (x : M × ℂ) := ∑' u : crossoverArcSimpleRoots
        (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ),
      crossoverArcRestrictionRootVelocityMark U V x.1 H η ε x.2 σ f u
    let F (x : M × ℂ) := K x.2*V₀ x
    have hF : Measurable F := (hK.comp measurable_snd).mul hVm
    change (∫⁻ x,F x ∂(ν.prod volume).restrict E)<∞
    rw [hRestr,lintegral_prod_symm F hF.aemeasurable]
    refine (lintegral_mono (g:=fun s ↦ K s*C) (fun s ↦ ?_)).trans_lt ?_
    · change (∫⁻ X,K s*V₀ (X,s) ∂ν)≤K s*C
      have hMs : Measurable (fun X : M ↦ V₀ (X,s)) :=
          hVm.comp (measurable_id.prodMk measurable_const)
      exact (lintegral_const_mul (K s) hMs).le.trans (mul_le_mul' le_rfl (hBound s).2)
    · simp_rw [mul_comm _ C]
      rw [lintegral_const_mul _ hK]
      exact ENNReal.mul_lt_top hC hK₀

set_option maxHeartbeats 600000 in
theorem exists_ae_crossoverArcRestrictionTrace_cutoff_Cauchy
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (hη : ∀ i∉V,η i=0)
    {ε : ℂ} (hε : ε≠0) (σ : ℂ) {J : ℝ} (hJ : 2≤J)
    {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ χ : ℂ→ℂ,ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ (∀ z,‖z‖≤J → χ z=1) ∧
      ∀ᵐ A ∂matrixLaw W l,
        let a := crossoverArcRestrictionTrace U V A H η ε σ f
        let g : ℂ→ℂ := χ*a
        (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z)=(Real.pi:ℂ)*(a 1-a 0) := by
  obtain ⟨C,_,hCut⟩ := exists_crossoverArcScaledCutoff
  obtain ⟨χ,hχ,hχc,hχNorm,hOne,hZero,hCap⟩ := hCut J (by linarith)
  exact ⟨χ,hχ,hχc,(fun z hz ↦ (hOne z hz).1),
    (ae_crossoverArcRestrictionTrace_cutoff_Cauchy hW U V hVU H η hη hε σ hJ
      hf hfc hχ hχc hχNorm hOne hZero hCap).mono (fun _ h ↦ h.2.2.2)⟩

end NHBandPoisson
