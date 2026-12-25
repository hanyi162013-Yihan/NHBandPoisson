module

public import NHBandPoisson.CrossoverArcRestrictionCompactTrace
public import NHBandPoisson.CrossoverArcRestrictionExceptionalParameters
public import NHBandPoisson.CrossoverArcRestrictionRootMomentMeasurable
public import NHBandPoisson.CrossoverArcTraceMomentCriterion

/-! The actual matrix pencil satisfies the sample Cauchy–Pompeiu
comparison as soon as its simple-root Palm moments are finite. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Matrix Metric Set Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

private theorem crossoverArcRestriction_norm_le_sq_add_one (a : ℂ) :
    ‖a‖≤1+‖a‖^2 := by nlinarith [sq_nonneg (‖a‖-1/2)]

set_option maxHeartbeats 2350000 in
theorem ae_crossoverArcRestrictionTrace_cutoff_Cauchy_of_palmMoments
    {W l : ℕ} (hW : 0<W)
    (U V : Finset (Site W l)) (hVU : V⊆U) (H η : Site W l→ℂ) (hη : ∀ i∉V,η i=0)
    {ε : ℂ} (hε : ε≠0) (σ : ℂ) {J : ℝ} (hJ : 2≤J)
    {f χ : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχNorm : ∀ z,‖χ z‖≤1)
    (hOne : ∀ z,‖z‖≤J → χ z=1 ∧ crossoverWirtingerBar χ z=0)
    (hZero : ∀ z,2*J≤‖z‖ → χ z=0 ∧ crossoverWirtingerBar χ z=0)
    {C : ℝ} (hCap : ∀ z,‖crossoverWirtingerBar χ z‖≤C/J) :
    let R (x : BandMatrix W l × ℂ) :=
      crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ)
    let ν := (matrixLaw W l).prod (volume : Measure ℂ)
    let E : Set (BandMatrix W l × ℂ) := Prod.snd ⁻¹' ball (0:ℂ) (2*J)
    (∫⁻ x in E,(∑' u : R x,crossoverArcRestrictionRootSquareMark U V x.1 H η ε x.2 σ f u) ∂ν)<∞ →
    (∀ w∈({0,1} : Set ℂ), (∫⁻ x in E,ENNReal.ofReal ‖x.2-w‖⁻¹*
      (∑' u : R x,crossoverArcRestrictionRootVelocityMark U V x.1 H η ε x.2 σ f u) ∂ν)<∞) →
    ∀ᵐ A ∂matrixLaw W l,
      let a := crossoverArcRestrictionTrace U V A H η ε σ f
      let g : ℂ→ℂ := χ*a
      MemLp g 2 (volume : Measure ℂ) ∧
        Integrable (fun z : ℂ ↦ z⁻¹*crossoverWirtingerBar g z) ∧
        Integrable (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar g z) ∧
        (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z)=(Real.pi:ℂ)*(a 1-a 0) := by
  intro R ν E hSquare hVelocity
  let Ω := BandMatrix W l
  let B₀ (x : Ω × ℂ) := ∑' u : R x,crossoverArcRestrictionRootSquareMark U V x.1 H η ε x.2 σ f u
  let V₀ (x : Ω × ℂ) := ∑' u : R x,crossoverArcRestrictionRootVelocityMark U V x.1 H η ε x.2 σ f u
  let B := E.indicator (fun x ↦ (U.card:ℝ≥0∞)*B₀ x)
  let V₁ := E.indicator V₀
  let S (A : Ω) := {s : ℂ | ¬(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable}
  let a (A : Ω) := crossoverArcRestrictionTrace U V A H η ε σ f
  have hE : MeasurableSet E := measurable_snd measurableSet_ball
  obtain ⟨hBm,hVm⟩ := measurable_crossoverArcRestriction_joint_rootMomentSums U V hVU H η ε σ hf
  have hBm' : Measurable B := (measurable_const.mul hBm).indicator hE
  have hVm' : Measurable V₁ := hVm.indicator hE
  have hB : (∫⁻ x,B x ∂ν)<∞ := by
    unfold B
    rw [lintegral_indicator hE,lintegral_const_mul _ hBm]
    exact ENNReal.mul_lt_top (by simp) hSquare
  let g (A : Ω) : ℂ→ℂ := χ*a A
  let K (w : ℂ) (x : Ω × ℂ) := ENNReal.ofReal ‖x.2-w‖⁻¹
  let collar : Set (Ω × ℂ) := Prod.snd ⁻¹' {z : ℂ | ‖z‖∈Ioo J (2*J)}
  let L := collar.indicator (fun x ↦ ENNReal.ofReal (C/J)*(1+B x))
  let D (x : Ω × ℂ) := V₁ x+L x
  have hK (w : ℂ) : Measurable (K w) := ((measurable_snd.sub measurable_const).norm.inv).ennreal_ofReal
  have hCollar : MeasurableSet collar :=
    measurable_snd (measurable_norm measurableSet_Ioo)
  have hLm : Measurable L :=
    (measurable_const.mul (measurable_const.add hBm')).indicator hCollar
  have hDm : Measurable D := hVm'.add hLm
  have hKLe (w : ℂ) (hw : w∈({0,1}:Set ℂ)) (x : Ω × ℂ) (hx : x∈collar) : K w x≤1 := by
    have hw' : ‖w‖≤1 := by
      rcases (show w=0 ∨ w=1 by simpa using hw) with rfl|rfl <;> simp
    have h : J<‖x.2‖ := hx.1
    have hT' : ‖x.2‖≤‖x.2-w‖+‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x.2-w) w
    have hN : 1≤‖x.2-w‖ := by linarith
    simpa only [K,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (inv_le_one_of_one_le₀ hN)
  have hVol : (∫⁻ x,E.indicator (fun _ ↦ (1:ℝ≥0∞)) x ∂ν)<∞ := by
    change (∫⁻ x,E.indicator (1 : (Ω × ℂ)→ℝ≥0∞) x ∂ν)<∞
    rw [lintegral_indicator_one hE]
    have hSet : E=(univ:Set Ω) ×ˢ ball (0:ℂ) (2*J) := by ext x; simp [E]
    rw [hSet]
    change (matrixLaw W l).prod (volume : Measure ℂ) _ < _
    rw [Measure.prod_prod,measure_univ,one_mul]
    exact measure_ball_lt_top
  have hLI : (∫⁻ x,L x ∂ν)<∞ := by
    have hComp (x : Ω × ℂ) : L x≤ENNReal.ofReal (C/J)*(E.indicator (fun _ ↦ 1) x+B x) := by
      unfold L
      by_cases hx : x∈collar
      · have hxE : x∈E := by simpa [E,Metric.mem_ball,dist_zero_right] using hx.2
        rw [indicator_of_mem hx,indicator_of_mem hxE]
      · rw [indicator_of_notMem hx]
        exact zero_le
    refine (lintegral_mono hComp).trans_lt ?_
    have hInd : Measurable (E.indicator (fun _ ↦ (1:ℝ≥0∞))) := measurable_const.indicator hE
    have hSum : Measurable (fun x ↦ E.indicator (fun _ ↦ (1:ℝ≥0∞)) x+B x) := hInd.add hBm'
    rw [lintegral_const_mul _ hSum,lintegral_add_left hInd]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hVol,hB⟩)
  have hD (w : ℂ) (hw : w∈({0,1}:Set ℂ)) : (∫⁻ x,K w x*D x ∂ν)<∞ := by
    have hKV : (∫⁻ x,K w x*V₁ x ∂ν)<∞ := by
      have he (x : Ω × ℂ) : K w x*V₁ x=E.indicator (fun p ↦ K w p*V₀ p) x := by
        by_cases hx : x∈E <;> simp [V₁,hx]
      simp_rw [he]
      rw [lintegral_indicator hE]
      exact hVelocity w hw
    have hKL : (∫⁻ x,K w x*L x ∂ν)<∞ := (lintegral_mono (fun x ↦ by
      by_cases hx : x∈collar
      · exact mul_le_of_le_one_left zero_le (hKLe w hw x hx)
      · simp [L,hx])).trans_lt hLI
    simp_rw [D,mul_add]
    have hM : Measurable (fun x ↦ K w x*V₁ x) := (hK w).mul hVm'
    rw [lintegral_add_left hM]
    exact ENNReal.add_lt_top.mpr ⟨hKV,hKL⟩
  have hEx := ae_finite_crossoverArcRestrictionPencilPolynomial_not_separable hW U V hVU H η hη hε σ
  have hDeg := ae_crossoverArcRestrictionPencilPolynomial_nonzero_degree hW U V hVU H η hη hε
  have hData : ∀ᵐ A ∂matrixLaw W l,(S A).Finite ∧ ContDiffOn ℝ 1 (g A) (S A)ᶜ ∧
      ∀ᵐ z ∂(volume : Measure ℂ),ENNReal.ofReal (‖g A z‖^2)≤B (A,z) ∧
        ENNReal.ofReal ‖crossoverWirtingerBar (g A) z‖≤D (A,z) := by
    filter_upwards [hEx,hDeg] with A hS hDegree
    have ha : ContDiffOn ℝ 1 (a A) (S A)ᶜ := by
      intro z hz
      exact (contDiffAt_crossoverArcRestrictionTrace_compact U V hVU A H η ε z σ hf hfc
        (not_not.mp hz)).contDiffWithinAt
    refine ⟨hS.1,hχ.contDiffOn.mul ha,?_⟩
    have hOff : ∀ᵐ z ∂(volume : Measure ℂ),z∉S A := by
      rw [ae_iff]
      simpa using hS.1.measure_zero (volume : Measure ℂ)
    filter_upwards [hOff,Measure.ae_ne (volume : Measure ℂ) (1:ℂ)] with z hz hz₁
    have hSep := not_not.mp hz
    have hLocal : ∀ᶠ x in 𝓝 (z,σ),
        let p := crossoverArcRestrictionPencilPolynomial U V A H η ε x.1 x.2
        p≠0 ∧ p.natDegree≤(crossoverArcRestrictionPencilPolynomial U V A H η ε z σ).natDegree := by
      filter_upwards with x
      have hAt := (hDegree z σ).2
      rw [ite_eq_right hz₁] at hAt
      refine ⟨(hDegree x.1 x.2).1,?_⟩
      rw [(hDegree x.1 x.2).2,hAt]
      split_ifs <;> first | exact Finset.card_le_card hVU | exact le_rfl
    have ha' : DifferentiableAt ℝ (a A) z := (contDiffAt_crossoverArcRestrictionTrace_compact
      U V hVU A H η ε z σ hf hfc hSep).differentiableAt one_ne_zero
    have hMul := crossoverWirtingerBar_mul (hχ.differentiable one_ne_zero z) ha'
    change crossoverWirtingerBar (g A) z=_ at hMul
    by_cases hzE : (A,z)∈E
    · have hSq : ENNReal.ofReal (‖a A z‖^2)≤B (A,z) := by
        unfold B
        rw [indicator_of_mem hzE]
        exact ofReal_sq_norm_crossoverArcRestrictionTrace_le_rootSquareMoment U V A H η ε z σ f
          (by rw [(hDegree z σ).2,ite_eq_right hz₁]) hSep
      have hV : ENNReal.ofReal ‖crossoverWirtingerBar (a A) z‖≤V₁ (A,z) := by
        unfold V₁
        rw [indicator_of_mem hzE]
        exact ofReal_norm_crossoverWirtingerBar_crossoverArcRestrictionTrace_le_rootVelocityMoment
          U V hVU A H η ε z σ hf.differentiable_one hSep hLocal
      have h₁ : ‖χ z*a A z‖≤‖a A z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχNorm z)
      have h₂ : ‖χ z*crossoverWirtingerBar (a A) z‖≤‖crossoverWirtingerBar (a A) z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχNorm z)
      refine ⟨(ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)).trans hSq,?_⟩
      rw [hMul]
      refine (ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add h₂ le_rfl))).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      apply add_le_add hV
      by_cases hzJ : ‖z‖≤J
      · rw [(hOne z hzJ).2,mul_zero,norm_zero,ENNReal.ofReal_zero]
        exact zero_le
      · have hcz : (A,z)∈collar := ⟨lt_of_not_ge hzJ,by simpa [E,Metric.mem_ball,dist_zero_right] using hzE⟩
        unfold L
        rw [indicator_of_mem hcz,norm_mul,mul_comm,ENNReal.ofReal_mul (norm_nonneg _)]
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hCap z))
        exact (ENNReal.ofReal_le_ofReal (crossoverArcRestriction_norm_le_sq_add_one _)).trans
          (by rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one]; exact add_le_add_right hSq 1)
    · have hz' : 2*J≤‖z‖ := le_of_not_gt (by simpa [E,Metric.mem_ball,dist_zero_right] using hzE)
      obtain ⟨hχ₀,hχD₀⟩ := hZero z hz'
      have hG : g A z=0 := by change χ z*a A z=0; rw [hχ₀,zero_mul]
      rw [hG,hMul,hχ₀,hχD₀]
      simp
  have hCompact : ∀ᵐ A ∂matrixLaw W l,HasCompactSupport (g A) ∧ (0:ℂ)∉S A ∧ (1:ℂ)∉S A :=
    hEx.mono (fun A h ↦ ⟨hχc.mul_right,h.2⟩)
  have hMoments := ae_crossoverArcTrace_memLp_and_integrable (matrixLaw W l) g S hBm' hDm hB hD hData
  filter_upwards [hMoments,hCompact,hData] with A hI hc hd
  have hA := integral_crossoverWirtingerBar_inv_difference_off_finite_L2
    hd.1 hd.2.1 hc.1 hI.1 hc.2.1 hc.2.2 hI.2.1 hI.2.2
  have h₀ : g A 0=a A 0 := by
    change χ 0*a A 0=a A 0
    rw [(hOne 0 (by simpa using (show 0≤J by linarith))).1,one_mul]
  have h₁ : g A 1=a A 1 := by
    change χ 1*a A 1=a A 1
    rw [(hOne 1 (by simpa using (show 1≤J by linarith))).1,one_mul]
  exact ⟨hI.1,hI.2.1,hI.2.2,by simpa only [h₀,h₁] using hA⟩

theorem exists_ae_crossoverArcRestrictionTrace_cutoff_Cauchy_of_palmMoments
    {W l : ℕ} (hW : 0<W)
    (U V : Finset (Site W l)) (hVU : V⊆U) (H η : Site W l→ℂ) (hη : ∀ i∉V,η i=0)
    {ε : ℂ} (hε : ε≠0) (σ : ℂ) {J : ℝ} (hJ : 2≤J)
    {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    let R (x : BandMatrix W l × ℂ) :=
      crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ)
    let ν := (matrixLaw W l).prod (volume : Measure ℂ)
    let E : Set (BandMatrix W l × ℂ) := Prod.snd ⁻¹' ball (0:ℂ) (2*J)
    (∫⁻ x in E,(∑' u : R x,crossoverArcRestrictionRootSquareMark U V x.1 H η ε x.2 σ f u) ∂ν)<∞ →
    (∀ w∈({0,1} : Set ℂ), (∫⁻ x in E,ENNReal.ofReal ‖x.2-w‖⁻¹*
      (∑' u : R x,crossoverArcRestrictionRootVelocityMark U V x.1 H η ε x.2 σ f u) ∂ν)<∞) →
    ∃ χ : ℂ→ℂ,ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ (∀ z,‖z‖≤J → χ z=1) ∧
      ∀ᵐ A ∂matrixLaw W l,
        let a := crossoverArcRestrictionTrace U V A H η ε σ f
        let g : ℂ→ℂ := χ*a
        (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z)=(Real.pi:ℂ)*(a 1-a 0) := by
  intro R ν E hSquare hVelocity
  obtain ⟨C,_,hCut⟩ := exists_crossoverArcScaledCutoff
  obtain ⟨χ,hχ,hχc,hχNorm,hOne,hZero,hCap⟩ := hCut J (by linarith)
  exact ⟨χ,hχ,hχc,(fun z hz ↦ (hOne z hz).1),
    (ae_crossoverArcRestrictionTrace_cutoff_Cauchy_of_palmMoments hW U V hVU H η hη hε σ hJ
      hf hfc hχ hχc hχNorm hOne hZero hCap hSquare hVelocity).mono (fun _ h ↦ h.2.2.2)⟩

end NHBandPoisson
