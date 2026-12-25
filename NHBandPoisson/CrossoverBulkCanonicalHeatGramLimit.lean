module

public import NHBandPoisson.CrossoverBulkCanonicalHeatMark
public import NHBandPoisson.CrossoverBulkRescaledRestrictedLimit
public import NHBandPoisson.CrossoverBulkHardSourceMoment
public import NHBandPoisson.CrossoverBulkFullRadialMomentSchedule
public import NHBandPoisson.CrossoverBulkPositiveGramChart

/-! Transfer the canonical orbital limit to the finite Gram sector and
ambient-width microscopic source. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "P[" l "]" => G×((J[l]→M)×(Y[l]×(Fin l→HermitianMatrixCoordinates (k+1))))

set_option maxHeartbeats 12500000 in
theorem CrossoverBulkCompactChartData.exists_crossoverBulkCanonicalHeatGramLimit_movingOffsets
    {δ τ εU : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : ℕ→F→ℂ) (hd : ∀ n,(diagonal (d n)).trace=0)
    {V₀ R₀ : ℝ} (hV₀ : 0≤V₀) (hR₀ : 0≤R₀)
    (hDn : ∀ᶠ n in atTop,‖d n‖≤V₀ ∧ ginibreHilbertSchmidtSq (diagonal (d n))≤R₀)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z) (hεU : 0<εU) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ ε₀ b₀ : ℝ,0<ε₀ ∧ 0<b₀ ∧ b₀≤εU ∧
      ∀ ε b r : ℝ,0<ε → ε≤ε₀ → 0<b → b≤b₀ → 0<r →
        let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
        let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
          (crossoverBulkHardAngularLikelihood b (t n) (W n) (q n) ζ (Z n))
        let η n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
          (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n:ℝ))
        let N n := (complexUnitaryHaar F).prod ((μ n).prod ((ν n).prod (η n)))
        let D n := crossoverBulkHeatGramSector (k:=k) (l:=l n) r
        let E n := crossoverBulkCanonicalHeatExponent (Z n) (a n) (d n) (W n:ℝ)
        let F₀ n := crossoverBulkCanonicalHeatDeterminant (Z n) (a n) (d n) (W n:ℝ)
        let f n (x : P[l n]) := Complex.exp ((((W n:ℝ)/((W n:ℝ)-(k+1:ℕ)):ℝ):ℂ)*E n x)*F₀ n x
        ∀ {c : ℂ},Tendsto (fun n ↦ ∫ x,crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n:ℝ) x ∂N n)
          atTop (𝓝 c) →
          (∀ᶠ n in atTop,Integrable (f n) ((N n).restrict (D n))) ∧
          Tendsto (fun n ↦ ∫ x in D n,f n x ∂N n) atTop (𝓝 c) := by
  intro q t hK
  have hq n : 0≤q n := sq_nonneg _
  have hqδ n : q n≤1-δ := by unfold q; linarith only [hBulk n]
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (Nat.cast_pos.mpr (hW n))
    ((hqδ n).trans_lt (sub_lt_self _ hδ))
  have hQ : Tendsto q atTop (𝓝 (‖a₀‖^2)) := ha.norm.pow 2
  obtain ⟨ρ,ε₀,e₀,hρ,hε₀,he₀,heU,K,Kpos,hKf,hKp,Pdec,hPdec,hTail⟩ :=
    hChart.exists_eventually_bulkHardFullRadialSchurFourthMoments_movingOffsets hδ hδ₁ hτ a a₀ ha hA hBulk
      l W hl hW hWide hRatio d hV₀ hR₀ hDn ζ hζ Z hZ hεU hK
  obtain ⟨b₀,hb₀,hbU,Kang,hKa,hAngular⟩ :=
    hChart.exists_eventually_bulkHardSourceAbsoluteExponentMoment_movingOffsets hδ hδ₁ hτ a a₀ ha hA hBulk
      l hl (fun n ↦ (W n:ℝ)) (fun n ↦ Nat.cast_pos.mpr (hW n)) hWide hRatio d hd hV₀ (hDn.mono fun _ h ↦ h.1) 12 (by decide) ζ hζ Z hZ hεU
  refine ⟨ε₀,min b₀ e₀,hε₀,lt_min hb₀ he₀,(min_le_left _ _).trans hbU,?_⟩
  intro ε b r hε hε' hb hb' hr μ ν η N D E F₀ f c hLim
  let H := complexUnitaryHaar F
  let P₀ n := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
  let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d n i)
  let γ n (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
  let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
  let tail n (s : P[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) 0
    (x n s.2.2.2) s.2.1 (ginibreClosedHeightReadout s.1 (γ n s.2.2.1))
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    fun _ ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : ∀ n,IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) (t n) (l n)) :=
    fun _ ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht _) _
  let : ∀ n,IsProbabilityMeasure (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)) :=
    fun _ ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ _ _
  let : ∀ n,SFinite (ν n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (η n) := fun _ ↦ Measure.withDensity.instSFinite
  have hP : ∀ᶠ n in atTop,η n univ≤Kpos ∧ (∫⁻ x,(tail n x)^4 ∂N n)≤K := by
    filter_upwards [hTail ε b hε hε' hb (hb'.trans (min_le_right _ _))] with n hn
    have h := (hn.2 0).1
    simp only [Measure.restrict_univ,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] at h
    exact ⟨hn.1,h⟩
  have hAng := hAngular b hb (hb'.trans (min_le_left _ _))
  have hUmass : ∀ᶠ n in atTop,ν n univ≤Kang := by
    filter_upwards [hAng] with n hn
    rw [← lintegral_one]
    refine (lintegral_mono fun y ↦ ?_).trans (hn (1:G))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  have hEN n : Measurable (E n) := measurable_crossoverBulkCanonicalHeatExponent (Z n) (hZ n) (a n) (d n) (W n)
  have hFN n : Measurable (F₀ n) := measurable_crossoverBulkCanonicalHeatDeterminant (Z n) (hZ n) (a n) (d n) (W n)
  have hElo : ∀ᶠ n in atTop,(N n) univ≤Kang*Kpos ∧
      (∫⁻ x,ENNReal.ofReal (Real.exp (12*‖E n x‖)) ∂N n)≤Kpos*Kang ∧
      (∫⁻ x,‖F₀ n x‖ₑ^4 ∂N n)≤K := by
    filter_upwards [hP,hAng,hUmass] with n hp hang hm
    refine ⟨?_,?_,?_⟩
    · change (H.prod ((μ n).prod ((ν n).prod (η n)))) univ≤_
      rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,
        ← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,← Set.univ_prod_univ,Measure.prod_prod]
      exact mul_le_mul' hm hp.1
    · let e₁ (p : G×Y[l n]) := crossoverSchurShiftedRadialExponent (a n) (d n) (W n:ℝ)
        (ginibreClosedHeightReadout p.1 (γ n p.2))
      have hR : Measurable (fun p : G×Y[l n] ↦ ginibreClosedHeightReadout p.1 (γ n p.2)) :=
        (measurable_ginibreClosedHeightReadout (l n)).comp (measurable_fst.prodMk
          ((measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)).comp measurable_snd))
      have hExp : Measurable (fun p : G×Y[l n] ↦ ENNReal.ofReal (Real.exp (12*‖e₁ p‖))) :=
        ((((measurable_crossoverSchurShiftedRadialExponent (a n) (d n) (W n:ℝ)).comp hR).norm.const_mul 12).exp).ennreal_ofReal
      have hJ u₀ : (∫⁻ y,ENNReal.ofReal (Real.exp (12*‖e₁ (u₀,y)‖)) ∂ν n)≤Kang := by
        simpa only [e₁,ginibreClosedHeightReadout_eq_anchor_prefix,Nat.cast_ofNat] using hang u₀
      have h := lintegral_prod_of_angular_moment_bound H (μ n) (ν n) (η n) hExp hJ
      rw [measure_univ,one_mul] at h
      exact h.trans (mul_le_mul' hp.1 le_rfl)
    · refine (lintegral_mono fun p ↦ ?_).trans hp.2
      apply pow_le_pow_left'
      unfold F₀ crossoverBulkCanonicalHeatDeterminant
      dsimp only
      rw [enorm_mul,← ofReal_norm (compactPhaseCharacter _ _),norm_compactPhaseCharacter,ENNReal.ofReal_one,one_mul]
      exact enorm_ginibreCanonicalShiftedSchurIntegral_le_tail_zero _ _ (Nat.cast_nonneg _) _ _ _
  have hOff := tendsto_ginibreFrameTrueTangentMeasure_offGramChart hδ hδ₁ (show 0<τ+1 by positivity) hr
    k q hq hqδ l W hl hWide (by simpa only [Nat.cast_add,Nat.cast_one] using hRatio.eventually_le_const (lt_add_one τ))
  obtain ⟨m,hm,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q
    (sq_nonneg ‖a₀‖) hδ hδ₁ hq hqδ hQ l W hl hW hWide hτ hRatio
  have hSmall : Tendsto (fun n ↦ N n (D n)ᶜ) atTop (𝓝 0) := by
    have hLim₀ := ENNReal.Tendsto.const_mul hOff (Or.inr hKa)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hLim₀) (.of_forall fun _ ↦ zero_le)
    filter_upwards [hUmass,hMass.eventually_lt_const ENNReal.ofReal_lt_top] with n hU hFin
    let : IsFiniteMeasure (P₀ n) := ⟨hFin⟩
    have hMap := map_crossoverBulkPositiveClippedReferenceDensity (k:=k) hδ hδ₁ (hq n) (hqδ n) (W n) (hW n) ε (hK n)
    change ((P₀ n).restrict (ginibreFrameClippingBox ε)).map _=η n at hMap
    change (H.prod ((μ n).prod ((ν n).prod (η n)))) (crossoverBulkHeatGramSector (k:=k) (l:=l n) r)ᶜ≤_
    rw [← hMap]
    exact (crossoverBulkHeatGramSector_compl_mass_le (μ n) (ν n) (P₀ n)
      (ginibreFrameClippingBox ε) r).trans (mul_le_mul' hU le_rfl)
  let s n := (k+1:ℝ)/((W n:ℝ)-(k+1:ℝ))
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-(k+1:ℝ)) hWide)).const_mul (k+1:ℝ)
    simpa only [s,Function.comp_def,div_eq_mul_inv,sub_eq_add_neg,mul_zero] using h
  have hLim' : Tendsto (fun n ↦ ∫ x,Complex.exp (E n x)*F₀ n x ∂N n) atTop (𝓝 c) := by
    simpa only [E,F₀,← crossoverBulkCanonicalOrbitalMark_eq_exp_mul_determinant] using hLim
  have hTrans := eventually_integrable_and_tendsto_bulkSourceRescale_restrict_of_moments N D
    (fun _ ↦ measurableSet_crossoverBulkHeatGramSector r) hSmall hs E F₀ hEN hFN
    (ENNReal.mul_ne_top hKa hKp) (ENNReal.mul_ne_top hKp hKa) hKf hElo hLim'
  have hEq : ∀ᶠ n in atTop,(fun x ↦ Complex.exp ((1+(s n:ℂ))*E n x)*F₀ n x)=f n := by
    filter_upwards [hWide.eventually_gt_atTop (k+1:ℝ)] with n hn
    have hq : ((W n:ℝ)-(k+1:ℝ))≠0 := sub_ne_zero.mpr hn.ne'
    have hV : 1+s n=(W n:ℝ)/((W n:ℝ)-(k+1:ℝ)) := by unfold s; field_simp [hq]; ring
    have hV' : (1+(s n:ℂ))=(((W n:ℝ)/((W n:ℝ)-(k+1:ℕ)):ℝ):ℂ) := by exact_mod_cast hV
    funext x
    rw [hV']
  exact ⟨(hTrans.1.and hEq).mono (fun n h ↦ h.2 ▸ h.1),hTrans.2.congr' (hEq.mono fun n h ↦ by rw [h])⟩

set_option maxHeartbeats 12500000 in
theorem CrossoverBulkCompactChartData.exists_crossoverBulkCanonicalHeatGramLimit
    {δ τ εU : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : F→ℂ) (hd : (diagonal d).trace=0)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z) (hεU : 0<εU) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ ε₀ b₀ : ℝ,0<ε₀ ∧ 0<b₀ ∧ b₀≤εU ∧
      ∀ ε b r : ℝ,0<ε → ε≤ε₀ → 0<b → b≤b₀ → 0<r →
        let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
        let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
          (crossoverBulkHardAngularLikelihood b (t n) (W n) (q n) ζ (Z n))
        let η n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
          (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n:ℝ))
        let N n := (complexUnitaryHaar F).prod ((μ n).prod ((ν n).prod (η n)))
        let D n := crossoverBulkHeatGramSector (k:=k) (l:=l n) r
        let E n := crossoverBulkCanonicalHeatExponent (Z n) (a n) d (W n:ℝ)
        let F₀ n := crossoverBulkCanonicalHeatDeterminant (Z n) (a n) d (W n:ℝ)
        let f n (x : P[l n]) := Complex.exp ((((W n:ℝ)/((W n:ℝ)-(k+1:ℕ)):ℝ):ℂ)*E n x)*F₀ n x
        ∀ {c : ℂ},Tendsto (fun n ↦ ∫ x,crossoverBulkCanonicalOrbitalMark (Z n) (a n) d (W n:ℝ) x ∂N n)
          atTop (𝓝 c) →
          (∀ᶠ n in atTop,Integrable (f n) ((N n).restrict (D n))) ∧
          Tendsto (fun n ↦ ∫ x in D n,f n x ∂N n) atTop (𝓝 c) :=
  hChart.exists_crossoverBulkCanonicalHeatGramLimit_movingOffsets hδ hδ₁ hτ a a₀ ha hA hBulk
    l W hl hW hWide hRatio (fun _ ↦ d) (fun _ ↦ hd) (norm_nonneg _) (ginibreHilbertSchmidtSq_nonneg' _)
    (.of_forall fun _ ↦ ⟨le_rfl,le_rfl⟩) ζ hζ Z hZ hεU


end NHBandPoisson
