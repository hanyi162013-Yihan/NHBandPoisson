module

public import NHBandPoisson.CrossoverArcRestrictionFiniteMoments
public import NHBandPoisson.CrossoverArcRestrictionFirstMoment

/-! Sharp expectations of the two Palm root marks give the
quantitative restriction comparison for the actual finite trace. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Metric Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem ofReal_norm_crossoverArcRestriction_le_kernel_ae
    {g : ℂ→ℂ}
    (h₀ : Integrable (fun z : ℂ ↦ z⁻¹*crossoverWirtingerBar g z))
    (h₁ : Integrable (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar g z))
    (hCauchy : (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z) =
      (Real.pi:ℂ)*(g 1-g 0))
    {J : ℝ} {F G : ℂ→ℝ≥0∞}
    (hDeriv : ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball (0:ℂ) (2*J)),
      ENNReal.ofReal ‖crossoverWirtingerBar g z‖≤F z+G z)
    (hOutside : ∀ᵐ z ∂(volume : Measure ℂ), z∉ball (0:ℂ) (2*J) → crossoverWirtingerBar g z=0) :
    ENNReal.ofReal (Real.pi*‖g 1-g 0‖)≤
      ∫⁻ z in ball (0:ℂ) (2*J),ENNReal.ofReal (crossoverArcRestrictionKernel z)*(F z+G z) := by
  let D := ball (0:ℂ) (2*J)
  let f (z : ℂ) := (z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z
  have hf : Integrable f := by
    simp only [f,sub_mul]
    exact h₀.sub h₁
  have hL : Real.pi*‖g 1-g 0‖≤∫ z,‖f z‖ := by
    have h := norm_integral_le_integral_norm (μ:=(volume:Measure ℂ)) f
    change (∫ z,f z)=_ at hCauchy
    rw [hCauchy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at h
    exact h
  have hN : (∫⁻ z,ENNReal.ofReal ‖f z‖) = ∫⁻ z in D,ENNReal.ofReal ‖f z‖ := by
    rw [← lintegral_indicator (show MeasurableSet D from measurableSet_ball)]
    apply lintegral_congr_ae
    filter_upwards [hOutside] with z hOut
    by_cases hz : z∈D
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      simp [f,hOut hz]
  calc
    _ ≤ ENNReal.ofReal (∫ z,‖f z‖) := ENNReal.ofReal_le_ofReal hL
    _ = ∫⁻ z in D,ENNReal.ofReal ‖f z‖ := by
      rw [ofReal_integral_eq_lintegral_ofReal hf.norm (.of_forall (fun _ ↦ norm_nonneg _)),hN]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hDeriv,ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℂ) (0:ℂ)),
        ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℂ) (1:ℂ))] with z hz hz₀ hz₁
      unfold f
      rw [norm_mul,norm_crossoverArcCauchyDifference_eq hz₀ hz₁,
        ENNReal.ofReal_mul (crossoverArcRestrictionKernel_nonneg z)]
      exact mul_le_mul' le_rfl hz

set_option maxHeartbeats 2150000 in
theorem exists_crossoverArcRestrictionTrace_expectedComparison :
    ∃ C≥(0:ℝ), ∀ {W l : ℕ} (_hW : 0<W)
      (U V : Finset (Site W l)) (_hVU : V⊆U) (H η : Site W l→ℂ) (_hη : ∀ i∉V,η i=0)
      {ε : ℂ} (_hε : ε≠0) (σ : ℂ) {J A B E : ℝ}
      (_hJ : 2≤J) (_hA : 0≤A) (_hB : 0≤B) (_hE : 0≤E)
      {f : ℂ→ℂ} (_hf : ContDiff ℝ 1 f) (_hfc : HasCompactSupport f),
      (∀ s∈ball (0:ℂ) (2*J), (∫⁻ X,(∑' u : crossoverArcSimpleRoots
          (crossoverArcRestrictionPencilPolynomial U V X H η ε s σ),
        crossoverArcRestrictionRootVelocityMark U V X H η ε s σ f u) ∂matrixLaw W l)≤ENNReal.ofReal A) →
      (∀ s∈ball (0:ℂ) (2*J), (∫⁻ X,crossoverArcRestrictionTraceAbsoluteRootSum U V X H η ε s σ f
        ∂matrixLaw W l)≤ENNReal.ofReal (B*(1+‖s‖*E))) →
      (∫⁻ X,ENNReal.ofReal (Real.pi*‖crossoverArcRestrictionTrace U V X H η ε σ f 1-
        crossoverArcRestrictionTrace U V X H η ε σ f 0‖) ∂matrixLaw W l)≤
        ENNReal.ofReal (A*(14*Real.pi+4*Real.pi*Real.log J) +
          C*B*(1/J+2*E)*(4*Real.pi*Real.log 2)) := by
  obtain ⟨C,hC,hCut⟩ := exists_crossoverArcScaledCutoff
  refine ⟨C,hC,?_⟩
  intro W l hW U V hVU H η hη ε hε σ J A B E hJ hA hB hE f hf hfc hInterior hTrace
  obtain ⟨χ,hχ,hχc,hχNorm,hOne,hZero,hCap⟩ := hCut J (by linarith)
  let Ω := BandMatrix W l
  let D := ball (0:ℂ) (2*J)
  let ν := matrixLaw W l
  let a (X : Ω) := crossoverArcRestrictionTrace U V X H η ε σ f
  let g (X : Ω) : ℂ→ℂ := χ*a X
  let F (x : Ω × ℂ) := ∑' u : crossoverArcSimpleRoots
      (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ),
    crossoverArcRestrictionRootVelocityMark U V x.1 H η ε x.2 σ f u
  let P (x : Ω × ℂ) := crossoverArcRestrictionTraceAbsoluteRootSum U V x.1 H η ε x.2 σ f
  let L (s : ℂ) := ENNReal.ofReal ‖crossoverWirtingerBar χ s‖
  let G (x : Ω × ℂ) := L x.2*P x
  let K (z : ℂ) := ENNReal.ofReal (crossoverArcRestrictionKernel z)
  have hF : Measurable F := (measurable_crossoverArcRestriction_joint_rootMomentSums U V hVU H η ε σ hf).2
  have hP : Measurable P := measurable_crossoverArcRestrictionTraceAbsoluteRootSum U V hVU H η ε σ
    hf.continuous.measurable
  have hL : Measurable L := (crossoverWirtingerBar_continuous hχ).norm.measurable.ennreal_ofReal
  have hG : Measurable G := (hL.comp measurable_snd).mul hP
  have hK : Measurable K := ENNReal.measurable_ofReal.comp measurable_crossoverArcRestrictionKernel
  have hFG : Measurable (fun x : Ω × ℂ ↦ K x.2*(F x+G x)) := (hK.comp measurable_snd).mul (hF.add hG)
  have hEa := ae_finite_crossoverArcRestrictionPencilPolynomial_not_separable hW U V hVU H η hη hε σ
  have hEd := ae_crossoverArcRestrictionPencilPolynomial_nonzero_degree hW U V hVU H η hη hε
  have hCauchy := ae_crossoverArcRestrictionTrace_cutoff_Cauchy hW U V hVU H η hη hε σ hJ
    hf hfc hχ hχc hχNorm hOne hZero hCap
  have hAt₀ (X : Ω) : g X 0=a X 0 := by
    change χ 0*a X 0=a X 0
    rw [(hOne 0 (by simpa using (show 0≤J by linarith))).1,one_mul]
  have hAt₁ (X : Ω) : g X 1=a X 1 := by
    change χ 1*a X 1=a X 1
    rw [(hOne 1 (by simpa using (show 1≤J by linarith))).1,one_mul]
  have hBound : ∀ᵐ X ∂ν,
      ENNReal.ofReal (Real.pi*‖a X 1-a X 0‖)≤∫⁻ z in D,K z*(F (X,z)+G (X,z)) := by
    filter_upwards [hEa,hEd,hCauchy] with X hE' hDegree hCa
    let S := {s : ℂ | ¬(crossoverArcRestrictionPencilPolynomial U V X H η ε s σ).Separable}
    have hOff : ∀ᵐ z ∂(volume : Measure ℂ),z∉S := by
      rw [ae_iff]
      simpa using hE'.1.measure_zero (volume : Measure ℂ)
    have hRegular (z : ℂ) (hz : z∉S) : DifferentiableAt ℝ (a X) z :=
      (contDiffAt_crossoverArcRestrictionTrace_compact U V hVU X H η ε z σ hf hfc
        (not_not.mp hz)).differentiableAt one_ne_zero
    have hMul (z : ℂ) (hz : z∉S) : crossoverWirtingerBar (g X) z=
        χ z*crossoverWirtingerBar (a X) z+a X z*crossoverWirtingerBar χ z :=
      crossoverWirtingerBar_mul (hχ.differentiable one_ne_zero z) (hRegular z hz)
    have hOutside : ∀ᵐ z ∂(volume : Measure ℂ),z∉D → crossoverWirtingerBar (g X) z=0 := by
      filter_upwards [hOff] with z hz hOut
      have hN : 2*J≤‖z‖ := le_of_not_gt (by simpa only [D,mem_ball,dist_zero_right] using hOut)
      rw [hMul z hz,(hZero z hN).1,(hZero z hN).2,zero_mul,mul_zero,add_zero]
    have hM : ∀ᵐ z ∂(volume : Measure ℂ).restrict D,
        ENNReal.ofReal ‖crossoverWirtingerBar (g X) z‖≤F (X,z)+G (X,z) := by
      filter_upwards [ae_restrict_of_ae hOff,
        ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℂ) (1:ℂ))] with z hz hZ₁
      have hP' := not_not.mp hz
      have hLoc : ∀ᶠ y in 𝓝 (z,σ),
          let p := crossoverArcRestrictionPencilPolynomial U V X H η ε y.1 y.2
          p≠0 ∧ p.natDegree≤(crossoverArcRestrictionPencilPolynomial U V X H η ε z σ).natDegree := by
        filter_upwards with y
        have hAt := (hDegree z σ).2
        rw [ite_eq_right hZ₁] at hAt
        refine ⟨(hDegree y.1 y.2).1,?_⟩
        rw [(hDegree y.1 y.2).2,hAt]
        split_ifs <;> first | exact Finset.card_le_card hVU | exact le_rfl
      have hD' := ofReal_norm_crossoverWirtingerBar_crossoverArcRestrictionTrace_le_rootVelocityMoment
        U V hVU X H η ε z σ hf.differentiable_one hP' hLoc
      have hA' := ofReal_norm_crossoverArcRestrictionTrace_le_absoluteRootSum U V X H η ε z σ f hP'
      have hχ' : ‖χ z*crossoverWirtingerBar (a X) z‖≤‖crossoverWirtingerBar (a X) z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχNorm z)
      rw [hMul z hz]
      refine (ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add hχ' le_rfl))).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      apply add_le_add hD'
      unfold G L
      rw [norm_mul,mul_comm,ENNReal.ofReal_mul (norm_nonneg _)]
      exact mul_le_mul' le_rfl hA'
    have hEq : (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar (g X) z)=
        (Real.pi:ℂ)*(g X 1-g X 0) := by
      rw [hAt₀ X,hAt₁ X]
      exact hCa.2.2.2
    have hCmp := ofReal_norm_crossoverArcRestriction_le_kernel_ae (g:=g X) hCa.2.1 hCa.2.2.1
      hEq hM hOutside
    simpa only [hAt₀ X,hAt₁ X] using hCmp
  have hCollar (z : ℂ) (hz : ‖z‖∈Ioo J (2*J)) :
      (∫⁻ X,G (X,z) ∂ν)≤ENNReal.ofReal ((C*B)/J*(1+‖z‖*E)) := by
    have hPD : Measurable (fun X : Ω ↦ P (X,z)) := hP.comp (measurable_id.prodMk measurable_const)
    have hzD : z∈D := by simpa only [D,mem_ball,dist_zero_right] using hz.2
    change (∫⁻ X,L z*P (X,z) ∂ν)≤_
    rw [lintegral_const_mul (L z) hPD]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (hCap z)) (hTrace z hzD)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0≤C/J)]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ X,(∫⁻ z in D,K z*(F (X,z)+G (X,z))) ∂ν := lintegral_mono_ae hBound
    _ = ∫⁻ z in D,K z*((∫⁻ X,F (X,z) ∂ν)+(∫⁻ X,G (X,z) ∂ν)) := by
      rw [lintegral_lintegral_swap hFG.aemeasurable]
      apply lintegral_congr
      intro z
      have hFz : Measurable (fun X : Ω ↦ F (X,z)) := hF.comp (measurable_id.prodMk measurable_const)
      have hGz : Measurable (fun X : Ω ↦ G (X,z)) := hG.comp (measurable_id.prodMk measurable_const)
      have hSum : Measurable (fun X : Ω ↦ F (X,z)+G (X,z)) := hFz.add hGz
      rw [lintegral_const_mul _ hSum,lintegral_add_left hFz]
    _ ≤ _ := lintegral_crossoverArcRestrictionKernel_cutoff_terms hJ hA (mul_nonneg hC hB) hE
      hF.lintegral_prod_left' hInterior
      (fun z hz ↦ by simp [G,L,(hOne z hz).2]) hCollar

end NHBandPoisson
