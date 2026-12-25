module

public import NHBandPoisson.CrossoverBulkClippingApproximation
public import NHBandPoisson.CrossoverBulkMovingRawHaar
public import NHBandPoisson.CrossoverBulkClippedLimitTransfer
public import NHBandPoisson.CrossoverBulkFullRadialMomentSchedule
public import NHBandPoisson.CrossoverBulkFullRadialOrbitalLimit
public import NHBandPoisson.CrossoverBulkOrbitalChartLimit

/-! The retained moving-bulk Haar integral converges with the strict
Schur entries and the physical determinant both unbounded. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology NNReal ComplexOrder BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "I" => FlagLowerEntry (k+1)→ℂ
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "R[" l "]" => J[l]→M
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "C[" l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "E[" l "]" => R[l]×(Y[l]×C[l])
local notation "CompactPath" => C(unitInterval,EuclideanSpace ℂ (F×F))
local notation "PositivePath" => (C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ))
local notation "Ω" => (G×I)×(CompactPath×PositivePath)

set_option maxHeartbeats 14000000 in
theorem exists_crossoverBulkHeat_rawSchurSource_strict_haar_limit_common_factor_movingOffsets
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    let hT₀ : 0<τ₀/(2/3) := div_pos hτ₀ (by norm_num)
    let B := crossoverCenterCompactBridge k hT₀
    let A := crossoverCholeskyEndpointBridge hT₀ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let η := crossoverMicroscopicStrictSchurMeasure k
    let H := complexUnitaryHaar F
    let μ₀ := (H.prod η).prod ((B:Measure CompactPath).prod (A:Measure PositivePath))
    ∃ (εU : ℝ) (ζ : G→M) (Z : ∀ n,Y[l n]→V[l n]) (b : ℕ→ℝ) (c : ℂ)
       (cP : ℝ≥0) (cU : ℝ),
      0<εU ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0<cP ∧ 0<cU ∧
      CrossoverBulkCompactChartData (k+1) l q εU ζ Z ∧
      ∀ (d : ℕ→F→ℂ) (d₀ : F→ℂ), Tendsto d atTop (𝓝 d₀) →
      (∀ n,(diagonal (d n)).trace=0) → (diagonal d₀).trace=0 →
      ∀ {V₀ : ℝ},0≤V₀ → (∀ n,‖d n‖≤V₀) →
      ∃ εPMax ρ eHMax : ℝ,0<εPMax ∧ 0<ρ ∧ 0<eHMax ∧ eHMax≤εU ∧
      ∀ εP eH : ℝ,0<εP → εP≤εPMax → 0<eH → eH≤eHMax →
      (∀ n,MeasurableSet (crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ (1:G)) (Z n) (b n))) ∧
      let w n := crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n)
      let g n (x : R[l n]) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let p n := crossoverBulkPositiveClippedReferenceDensity εP (q n) (W n:ℝ)
      let N n := H.prod (((μ n).withDensity (g n)).prod (((ν n).withDensity (w n)).prod ((κ n).withDensity (p n))))
      Tendsto (fun n ↦ (N n) (Prod.snd ⁻¹' (crossoverBulkRetainedNormalizedChart
        (fun _ : Y[l n] ↦ (1:G)) (Z n) (b n))ᶜ)) atTop (𝓝 0) ∧
      let G₀ (n : ℕ) (z : I×(G×E[l n])) :=
        crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) (d n) (schurFlagUpperOfSpectral (d n) z.1) id z.2
      let v := Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*(cU:ℂ)*(cP:ℂ)
      (∀ᶠ n in atTop,Integrable (G₀ n) (η.prod (N n))) ∧
      Tendsto (fun n ↦ ∫ z,G₀ n z ∂η.prod (N n)) atTop
        (𝓝 (v*(∫ z,crossoverCenterContinuumWindingSource d₀ z*crossoverCenterContinuumBorderAt τ₀ d₀ z ∂μ₀))) ∧
      let P n := H.prod (((μ n).restrict (ginibreScalarWishartTube ρ)).prod
        ((((ν n).withDensity (w n)).restrict (crossoverRetainedAngularChart eH)).prod ((κ n).withDensity (p n))))
      (∀ᶠ n in atTop,Integrable (crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n)) (P n)) ∧
      Tendsto (fun n ↦ ∫ z,crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n) z ∂P n) atTop
        (𝓝 (v*(∫ z,crossoverCenterContinuumWindingSource d₀ z*crossoverCenterContinuumBorderAt τ₀ d₀ z ∂μ₀))) ∧
      let Pfull n := H.prod ((μ n).prod
        ((((ν n).withDensity (w n)).restrict (crossoverRetainedAngularChart eH)).prod ((κ n).withDensity (p n))))
      (∀ᶠ n in atTop,Integrable (crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n)) (Pfull n)) ∧
      Tendsto (fun n ↦ ∫ z,crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n) z ∂Pfull n) atTop
        (𝓝 (v*(∫ z,crossoverCenterContinuumWindingSource d₀ z*crossoverCenterContinuumBorderAt τ₀ d₀ z ∂μ₀))) := by
  intro l W q t ν μ c₀ hK κ τ₀ hτ₀ hT₀ B A η H μ₀
  obtain ⟨εU,ε₀,ζ,Z,b,c,A',B',cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hA',hChart,hSchedule,hLoop,
    HRaw⟩ :=
      exists_crossoverBulkHeat_rawSchurSource_strict_haar_border_tests_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk
        r L hr hL hSize hRatio hK
  refine ⟨εU,ζ,Z,b,c,cP,cU,hεU,hζ,hZ,hb,hb₀,hcP,hcU,hChart,?_⟩
  intro d d₀ hD hd hd₀ V₀ hV₀ hDn
  obtain ⟨εMax,eFixed,hεMax,hεMax',heFixed,heFixedU,hRaw⟩ := HRaw d₀ hd₀
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hl₃ n : 3≤l n+1 := by have := hSize n; dsimp [l]; omega
  have hW n : 0<W n := Nat.succ_pos _
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hWr n : 0<(W n:ℝ) := Nat.cast_pos.mpr (hW n)
  obtain ⟨εMov,hεMov,hCompare⟩ := hChart.exists_crossoverBulkMovingRawHaar_comparison
    hδ hδ₁ hτ hεU a a₀ ha hA hBulk l W hl hl₃ hW hWide hRat d d₀ hD hd hd₀ hV₀ hDn ζ hζ Z hZ
    b (fun n ↦ (hb n).le) hb₀ hK
  have hHS n : ginibreHilbertSchmidtSq (diagonal (d n))≤((k+1:ℝ)*V₀)^2 := by
    simpa only [zero_smul,sub_zero,add_zero] using ginibreHilbertSchmidtSq_diagonal_sub_scalar_le
      (d n) 0 (by simpa only [l2_opNorm_diagonal] using hDn n) (show ‖(0:ℂ)‖≤(0:ℝ) by simp)
  obtain ⟨eS,heS,heSU,Kα,hKa,hAngAbs⟩ :=
    hChart.exists_eventually_bulkHardSourceAbsoluteExponentMoment_movingOffsets
      hδ hδ₁ hτ a a₀ ha hA hBulk l hl (fun n ↦ (W n:ℝ)) hWr hWide hRat
      d hd hV₀ (.of_forall hDn) 4 (by decide) ζ hζ Z hZ hεU
  obtain ⟨ρ,εTail,eTail,hρ,hεTail,heTail,heTU,Ktail,Kpos,hKt,hKp,Edecay,hDecay,hTail⟩ :=
    hChart.exists_eventually_bulkHardFullRadialSchurFourthMoments_movingOffsets hδ hδ₁ hτ a a₀ ha hA hBulk
      l W hl hW hWide hRat d hV₀ (sq_nonneg _) (.of_forall fun n ↦ ⟨hDn n,hHS n⟩) ζ hζ Z hZ hεU hK
  let εPMax := min (min εMax εMov) εTail
  let eHMax := min eTail eS
  have hεPMax : 0<εPMax := lt_min (lt_min hεMax hεMov) hεTail
  have heHMax : 0<eHMax := lt_min heTail heS
  have heHMaxU : eHMax≤εU := (min_le_left _ _).trans heTU
  refine ⟨εPMax,ρ,eHMax,hεPMax,hρ,heHMax,heHMaxU,?_⟩
  intro εP eH hεP hεP' heH heH'
  have heHU : eH≤εU := heH'.trans heHMaxU
  have heHeS : eH≤eS := heH'.trans (min_le_right _ _)
  obtain ⟨hw,⟨Kmass,hKm,hMass⟩,hCut,hExit,_,⟨MR,MU,MP,MK,hMR,hMU,hMP,hMK,hScalar⟩,hTests⟩ :=
    hRaw εP hεP (hεP'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨hCut,?_⟩
  intro w g p N
  have hExitH : Tendsto (fun n ↦ (N n) (Prod.snd ⁻¹' (crossoverBulkRetainedNormalizedChart
      (fun _ : Y[l n] ↦ (1:G)) (Z n) (b n))ᶜ)) atTop (𝓝 0) := by
    let C₀ n := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ (1:G)) (Z n) (b n)
    have hw₀ n : Measurable (w n) := hw n
    have hg₀ n : Measurable (g n) := ((Complex.measurable_re.comp
      (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
    have hp₀ n : Measurable (p n) := measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _
    have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (by unfold W; positivity) (by linarith only [hBulk n,hδ])
    let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
      fun _ ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
    let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
    let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
    let : ∀ n,IsProbabilityMeasure (κ n) := fun _ ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK _) _
    let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
    refine hExit.congr fun n ↦ ?_
    have hEq : Prod.snd ⁻¹' (C₀ n)ᶜ=(univ : Set G) ×ˢ (C₀ n)ᶜ := by ext z; simp
    change (((μ n).prod ((ν n).prod (κ n))).withDensity
      (fun z : E[l n] ↦ g n z.1*(w n z.2.1*p n z.2.2))) ((C₀ n)ᶜ)=(N n) (Prod.snd ⁻¹' (C₀ n)ᶜ)
    rw [hEq]
    let ν₁ := ((μ n).withDensity (g n)).prod (((ν n).withDensity (w n)).prod ((κ n).withDensity (p n)))
    let : SFinite ((μ n).withDensity (g n)) := Measure.withDensity.instSFinite
    let : SFinite ((ν n).withDensity (w n)) := Measure.withDensity.instSFinite
    let : SFinite ((κ n).withDensity (p n)) := Measure.withDensity.instSFinite
    let : SFinite ν₁ := by unfold ν₁; infer_instance
    change _=(H.prod ν₁) (univ ×ˢ (C₀ n)ᶜ)
    rw [Measure.prod_prod,measure_univ,one_mul]
    have hUP : Measurable (fun uv : Y[l n]×C[l n] ↦ w n uv.1*p n uv.2) :=
      ((hw₀ n).comp measurable_fst).mul ((hp₀ n).comp measurable_snd)
    unfold ν₁
    rw [prod_withDensity (hw₀ n) (hp₀ n),prod_withDensity (hg₀ n) hUP]
  refine ⟨hExitH,?_⟩
  intro G₀ v
  let R n := (μ n).restrict (ginibreScalarWishartTube ρ)
  let U n := ((ν n).withDensity (w n)).restrict (crossoverRetainedAngularChart eH)
  let κ' n := (κ n).withDensity (p n)
  let P n := H.prod ((R n).prod ((U n).prod (κ' n)))
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (Nat.cast_pos.mpr (hW n)) (by linarith only [hBulk n,hδ])
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    fun _ ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,IsProbabilityMeasure (κ n) := fun _ ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK _) _
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  let : ∀ n,SFinite ((μ n).withDensity (g n)) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite ((ν n).withDensity (w n)) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite ((κ n).withDensity (p n)) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (N n) := fun n ↦ by
    change SFinite (H.prod (((μ n).withDensity (g n)).prod (((ν n).withDensity (w n)).prod ((κ n).withDensity (p n)))))
    infer_instance
  have hU n : (ν n).withDensity (crossoverBulkHardAngularLikelihood eH (t n) (W n) (q n) ζ (Z n))=U n :=
    withDensity_crossoverBulkHardAngularLikelihood_eq_restrict heHU _ _ _ ζ (Z n) (ν n)
  let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d n i
  let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
  let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
  let Pfull n := H.prod ((μ n).prod ((U n).prod (κ' n)))
  let P₁ n := H.prod (((μ n).restrict (crossoverWishartRadiusBadSet ρ)).prod ((U n).prod (κ' n)))
  let tail n (r : ℝ) (p : G×E[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r
    (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
  have hMomFull : ∀ᶠ n in atTop,κ' n univ≤Kpos ∧ ∀ r : ℝ,
      (∫⁻ p,(tail n r p)^4 ∂Pfull n)≤ENNReal.ofReal (Real.exp (-r))*Ktail ∧
      (∫⁻ p,(tail n r p)^4 ∂P₁ n)≤ENNReal.ofReal (Real.exp (-r))*(Ktail*Edecay n) := by
    filter_upwards [hTail εP eH hεP (hεP'.trans (min_le_right _ _)) heH (heH'.trans (min_le_left _ _))] with n hn
    refine ⟨hn.1,fun r ↦ ?_⟩
    unfold Pfull P₁
    rw [← hU n]
    nth_rw 1 [← Measure.restrict_univ (μ:=μ n)]
    exact hn.2 r
  have hMom : ∀ᶠ n in atTop,κ' n univ≤Kpos ∧
      ∀ r : ℝ,(∫⁻ p,(tail n r p)^4 ∂P n)≤ENNReal.ofReal (Real.exp (-r))*Ktail := by
    filter_upwards [hMomFull] with n hn
    let : SFinite (U n) := by
      show SFinite (((ν n).withDensity (w n)).restrict _)
      infer_instance
    let : SFinite (κ' n) := Measure.withDensity.instSFinite
    have hP : P n≤Pfull n := Measure.prod_mono le_rfl (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact ⟨hn.1,fun s ↦ (lintegral_mono' hP le_rfl).trans (hn.2 s).1⟩
  let CS (n : ℕ) : Set Y[l n] :=
    {y | (∀ i,ginibreAngularStepEnergy (y i)<eS) ∧ ginibreOrderedFinProduct y=1}
  let Ex n (u : G) (y : Y[l n]) := crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
    (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val)
  have hAng : ∀ᶠ n in atTop,∀ u : G,
      (∫⁻ y,‖(CS n).indicator (fun y₀ ↦ Complex.exp (Ex n u y₀)) y‖ₑ^4
        ∂(ν n).withDensity (w n))≤Kα := by
    filter_upwards [hAngAbs eS heS le_rfl] with n hn u
    let D : Set Y[l n] := crossoverRetainedAngularChart eS
    let E (y : Y[l n]) := ENNReal.ofReal (Real.exp ((4:ℝ)*‖Ex n u y‖))
    have hD : MeasurableSet D := measurableSet_crossoverRetainedAngularChart _
    refine (lintegral_mono (g:=D.indicator E) (fun y ↦ ?_)).trans ?_
    · by_cases hy : y∈CS n
      · rw [indicator_of_mem hy,indicator_of_mem (show y∈D from hy.1),← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        unfold E
        rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_exp_le_exp_norm _) 4)
      · simp only [indicator_of_notMem hy,enorm_zero,zero_pow (by decide : (4:ℕ)≠0),zero_le]
    · rw [lintegral_indicator hD]
      change (∫⁻ y,E y ∂(((ν n).withDensity (crossoverBulkHardAngularLikelihood εU
        (t n) (W n) (q n) ζ (Z n))).restrict (crossoverRetainedAngularChart eS)))≤Kα
      have hRef : (((ν n).withDensity (crossoverBulkHardAngularLikelihood εU
          (t n) (W n) (q n) ζ (Z n))).restrict (crossoverRetainedAngularChart eS)) =
          (ν n).withDensity (crossoverBulkHardAngularLikelihood eS (t n) (W n) (q n) ζ (Z n)) :=
        (withDensity_crossoverBulkHardAngularLikelihood_eq_restrict heSU (q n) (t n) (W n) ζ (Z n) (ν n)).symm
      rw [hRef]
      exact hn u
  let μ' n := (μ n).withDensity (g n)
  have hCompare₀ := hCompare εP hεP (hεP'.trans ((min_le_left _ _).trans (min_le_right _ _))) μ'
    (fun _ ↦ Measure.withDensity.instSFinite) hMR hMU hMP
    (hScalar.mono fun n hn ↦ ⟨hn.1,hn.2.1,hn.2.2.1⟩) hCut hMK
    (hScalar.mono fun n hn ↦ hn.2.2.2)
  have hApprox := exists_eventually_crossoverBulkRawSchurMark_clipping_error_le_movingOffsets (ε:=εP)
    hδ hδ₁ hτ hρ heH heHU heHeS l W hl hl₃ hW hWide hRat
      a a₀ ha hA hBulk d hd hV₀ hDn ζ Z hZ hChart b (fun n ↦ (hb n).le) hb₀ hK hCut
      hKm hKp hKa hKt hMass hMom hAng
  have hT : τ/(2*(1-‖a₀‖^2)/3)=τ₀/(2/3) := by
    unfold τ₀ crossoverEffectiveRatio
    rw [div_div,show (1-‖a₀‖^2)*(2/3)=2*(1-‖a₀‖^2)/3 by ring]
  have hCompactEq {T₁ T₂ : ℝ} (hEq : T₁=T₂) (h₁ : 0<T₁) (h₂ : 0<T₂) :
      crossoverCenterCompactBridge k h₁=crossoverCenterCompactBridge k h₂ := by
    subst T₂
    rfl
  have hConeEq {T₁ T₂ : ℝ} (hEq : T₁=T₂) (h₁ : 0<T₁) (h₂ : 0<T₂) :
      crossoverCholeskyEndpointBridge h₁ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)=
        crossoverCholeskyEndpointBridge h₂ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k) := by
    subst T₂
    rfl
  let hT' : 0<τ/(2*(1-‖a₀‖^2)/3) := div_pos hτ (by linarith only [hA,hδ])
  have hB' : B'=B := (eq_of_crossoverCompactBridgeHasSchedules _ hT' hSchedule
    (crossoverCenterCompactBridge_hasSchedules k hT')).trans (hCompactEq hT hT' hT₀)
  have hAeq : A'=cP • A.toFiniteMeasure := hA'.trans
    (congrArg (fun bridge : ProbabilityMeasure PositivePath ↦ cP • bridge.toFiniteMeasure) (hConeEq hT hT' hT₀))
  have hLoop₀ : ∀ᵐ y ∂(B:Measure CompactPath),y∈crossoverSourceCompactBasedLoopSet (k+1) := hB' ▸ hLoop
  let S (s : ℕ) : Set I := Metric.closedBall 0 (s:ℝ)
  let Q (s : ℕ) := (fun p : Ω ↦ p.1.2) ⁻¹' S s
  let Clip (j : ℕ) : ℂ→ᵇℂ := crossoverComplexClip (j+1:ℝ) (by positivity)
  let L₀ := ∫ z,crossoverCenterContinuumWindingSource d₀ z*crossoverCenterContinuumBorderAt τ₀ d₀ z ∂μ₀
  let F₀ (s : ℕ×ℕ) := v*(∫ z in Q s.1,
    crossoverCenterContinuumWindingSource d₀ z*Clip s.2 (crossoverCenterContinuumBorderAt τ₀ d₀ z) ∂μ₀)
  let G₁ (s : ℕ×ℕ) (n : ℕ) (z : I×(G×E[l n])) :=
    (S s.1).indicator (fun z₀ ↦ crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) (d n)
      (schurFlagUpperOfSpectral (d n) z₀) (Clip s.2) z.2) z.1
  have hLim : Tendsto F₀ (atTop ×ˢ atTop) (𝓝 (v*L₀)) :=
    (tendsto_integral_crossoverBulkCenter_independent_clips hτ₀ d₀).const_mul v
  have hG₀ n : Measurable (G₀ n) := measurable_crossoverBulkRawSchurMark_joint (Z n) (hZ n)
    (b n) (W n) (a n) (by linarith only [hBulk n,hδ]) (d n) _
    (continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id))
    id measurable_id (hCut n)
  have hRawResult : (∀ᶠ n in atTop,Integrable (G₀ n) (η.prod (N n))) ∧
      Tendsto (fun n ↦ ∫ z,G₀ n z ∂η.prod (N n)) atTop (𝓝 (v*L₀)) := by
    refine eventually_integrable_and_tendsto_of_independent_clip_approximations
      (fun n ↦ η.prod (N n)) G₀ hG₀ G₁ F₀ (v*L₀) hLim ?_ ?_
    · intro s
      let ηs := η.restrict (S s.1)
      have hS : MeasurableSet (S s.1) := Metric.isClosed_closedBall.measurableSet
      let : IsFiniteMeasure ηs := by
        unfold ηs η crossoverMicroscopicStrictSchurMeasure
        rw [Measure.restrict_smul]
        constructor
        rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top
          (isCompact_closedBall (0:I) (s.1:ℝ)).measure_lt_top
      have hη : ηs≤η := Measure.restrict_le_self
      have hClip := hTests ηs (Clip s.2) (uniformContinuous_crossoverComplexClip _)
      have hν n : N n=H.prod (((μ n).prod ((ν n).prod (κ n))).withDensity
          (fun p₀ : E[l n] ↦ g n p₀.1*(w n p₀.2.1*p n p₀.2.2))) := by
        have hD : Measurable (g n) := ((Complex.measurable_re.comp
          (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
        have hP : Measurable (p n) := measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _
        have hU : Measurable (w n) := hw n
        have hUP : Measurable (fun uv : Y[l n]×C[l n] ↦ w n uv.1*p n uv.2) :=
          (hU.comp measurable_fst).mul (hP.comp measurable_snd)
        unfold N
        rw [prod_withDensity hU hP]
        exact congrArg (fun A ↦ H.prod A) (prod_withDensity hD hUP)
      let Z₁ (n : ℕ) (z : I×(G×E[l n])) :=
        crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) (d n)
          (schurFlagUpperOfSpectral (d n) z.1) (Clip s.2) z.2
      let Z₀ (n : ℕ) (z : I×(G×E[l n])) :=
        crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d₀
          (schurFlagUpperOfSpectral d₀ z.1) (Clip s.2) z.2
      have hDiff := hCompare₀ ηs (Clip s.2) (uniformContinuous_crossoverComplexClip _)
      change (∀ᶠ n in atTop,Integrable (Z₁ n-Z₀ n) (ηs.prod (N n))) ∧
        Tendsto (fun n ↦ ∫ z,(Z₁ n-Z₀ n) z ∂ηs.prod (N n)) atTop (𝓝 0) at hDiff
      have hFixed : ∀ᶠ n in atTop,Integrable (Z₀ n) (ηs.prod (N n)) := by
        filter_upwards [hClip.1] with n hn
        rw [hν n]
        exact hn
      have hMoving : ∀ᶠ n in atTop,Integrable (Z₁ n) (ηs.prod (N n)) := by
        filter_upwards [hFixed,hDiff.1] with n h₀ hΔ
        exact (hΔ.add h₀).congr (.of_forall fun z ↦ by simp only [Pi.add_apply,Pi.sub_apply,sub_add_cancel])
      have hIntegralDiff : Tendsto
          (fun n ↦ (∫ z,Z₁ n z ∂ηs.prod (N n)) - (∫ z,Z₀ n z ∂ηs.prod (N n))) atTop (𝓝 0) := by
        refine hDiff.2.congr' ?_
        filter_upwards [hFixed,hMoving] with n h₀ h₁
        exact integral_sub h₁ h₀
      have hInd n : G₁ s n=((Prod.fst : I×(G×E[l n])→I) ⁻¹' S s.1).indicator (Z₁ n) := by
        funext z
        by_cases hz : z.1∈S s.1 <;> simp [G₁,Z₁,hz]
      have hμ n : ηs.prod (N n)=(η.prod (N n)).restrict ((Prod.fst : I×(G×E[l n])→I) ⁻¹' S s.1) := by
        unfold ηs
        rw [Measure.restrict_prod_eq_prod_univ]
        congr 1
        ext z
        simp
      have hI : ∀ᶠ n in atTop,Integrable (G₁ s n) (η.prod (N n)) := by
        filter_upwards [hMoving] with n hn
        rw [hInd,integrable_indicator_iff (measurable_fst hS),IntegrableOn,← hμ]
        exact hn
      refine ⟨hI,?_⟩
      have hRes : (H.prod ηs).prod ((B:Measure CompactPath).prod (A:Measure PositivePath))=μ₀.restrict (Q s.1) := by
        let U := (B:Measure CompactPath).prod (A:Measure PositivePath)
        have hQ : Q s.1=((univ : Set G) ×ˢ S s.1) ×ˢ (univ : Set (CompactPath×PositivePath)) := by
          ext z
          simp [Q]
        change (H.prod ηs).prod U=((H.prod η).prod U).restrict (Q s.1)
        rw [hQ,← Measure.restrict_prod_eq_prod_univ,← Measure.prod_restrict,Measure.restrict_univ]
      have hId := integral_crossoverBulkContinuumMark_eq_center hτ₀ d₀ ηs hη
        (Clip s.2) (Clip s.2).continuous.measurable (norm_crossoverComplexClip_le _)
          (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)) cP cU hLoop₀
      rw [hRes] at hId
      have hT' : Real.sqrt (τ/(2*(1-‖a₀‖^2)/3))=Real.sqrt (crossoverBrownianTime τ₀) := by
        symm
        exact congrArg Real.sqrt (crossoverBrownianTime_effectiveRatio_eq_bulkHeatTime τ a₀)
      have hValue₀ : Tendsto (fun n ↦ ∫ z,Z₀ n z ∂ηs.prod (N n)) atTop (𝓝 _) :=
        hClip.2.congr fun n ↦ by
          change _=(∫ z,Z₀ n z ∂ηs.prod (N n))
          rw [hν n]
          rfl
      have hValue := hValue₀.add hIntegralDiff
      simp only [add_zero] at hValue
      simp only [hB',hAeq,hT',FiniteMeasure.toMeasure_smul,ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] at hValue
      convert hValue using 1
      · funext n
        rw [hInd,integral_indicator (measurable_fst hS),← hμ]
        change (∫ z,Z₁ n z ∂ηs.prod (N n)) =
          (∫ z,Z₀ n z ∂ηs.prod (N n))+
            ((∫ z,Z₁ n z ∂ηs.prod (N n))-(∫ z,Z₀ n z ∂ηs.prod (N n)))
        abel
      · congr 1
        exact hId.symm
    · intro e he
      obtain ⟨sMin,_,h₀⟩ := hApprox e he
      refine ⟨sMin,fun s hs ↦ ?_⟩
      obtain ⟨RMin,_,h₁⟩ := h₀ (s:ℝ) hs
      exact ⟨RMin,fun R hR ↦ h₁ (R+1:ℝ) hR (by positivity)⟩
  refine ⟨hRawResult.1,hRawResult.2,?_⟩
  let : ∀ n,SFinite (κ' n) := fun _ ↦ Measure.withDensity.instSFinite
  have hSupport := eventually_crossoverBulkRawSchurMark_clipping_support_movingOffsets hδ hδ₁ hρ heH heHU
    heHeS l W hl hl₃ hW hRat a hBulk d hd hV₀ hDn t ht ζ Z hChart b (fun n ↦ (hb n).le) hb₀ κ'
  have hWInf : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  obtain ⟨KI,hKI,hInv⟩ := eventually_crossoverBulkRadial_inv_tilt_moment_le
    k hδ hδ₁ a a₀ ha hA (.of_forall hBulk) l W hl hWInf hRat
  have hAllMass := (hMass.and (hMom.and hInv)).mono fun n hn ↦ And.intro hn.1 (And.intro hn.2.1.1 hn.2.2)
  have hMom₀ : ∀ᶠ n in atTop,
      (∫⁻ p : G×E[l n],(ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) 0
        (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1)))^4 ∂P n)≤Ktail :=
    hMom.mono fun n hn ↦ by simpa only [neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] using hn.2 0
  have hAllMom := hMom₀.and hAng
  have hRetained := eventually_integrable_and_tendsto_crossoverBulkOrbital_of_retained_movingOffsets l hl₃
    (fun n ↦ (W n:ℝ)) (fun n ↦ Nat.cast_pos.mpr (hW n)) a
      (fun n ↦ by linarith only [hBulk n,hδ]) d hd Z hZ b μ
        (fun n ↦ (ν n).withDensity (w n)) κ' ρ eH eS heHeS hCut
          (hSupport.mono fun _ h ↦ h.1) (hSupport.mono fun _ h ↦ h.2) hExitH
          hKm hKp hKt hKa hKI hAllMass hAllMom hRawResult.1 hRawResult.2

  refine ⟨hRetained.1,hRetained.2,?_⟩
  let A₀ (n : ℕ) : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<eS) ∧ ginibreOrderedFinProduct y=1}
  have hAV n : ∀ᵐ y ∂U n,y∈A₀ n := by
    have hCl : ∀ᵐ y ∂U n,ginibreOrderedFinProduct y=1 := ae_mono Measure.restrict_le_self
      ((withDensity_absolutelyContinuous (ν n) (w n)).ae_le (ae_ginibreSpectralHeatBridge_product_one _ _ _))
    have hs := ae_restrict_mem (μ:=(ν n).withDensity (w n)) (measurableSet_crossoverRetainedAngularChart eH)
    filter_upwards [hs,hCl] with y hStep hClosed
    exact ⟨fun i ↦ (hStep i).trans_le heHeS,hClosed⟩
  have hUmass : ∀ᶠ n in atTop,(U n) univ≤Kmass ∧ (κ' n) univ≤Kpos :=
    (hMass.and hMomFull).mono fun _ h ↦ And.intro ((Measure.restrict_le_self univ).trans h.1) h.2.1
  have hAng' := hAng.mono fun n hn u ↦
    (lintegral_mono' (show U n≤(ν n).withDensity (w n) from Measure.restrict_le_self) le_rfl).trans (hn u)
  have hTail₀ : ∀ᶠ n in atTop,(∫⁻ p,(tail n 0 p)^4 ∂Pfull n)≤Ktail ∧
      (∫⁻ p,(tail n 0 p)^4 ∂P₁ n)≤Ktail*Edecay n :=
    hMomFull.mono fun n hn ↦ by simpa only [neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] using hn.2 0
  let : ∀ n,SFinite (U n) := fun n ↦ by
    show SFinite (((ν n).withDensity (w n)).restrict _)
    infer_instance
  exact eventually_integrable_and_tendsto_bulkOrbital_full_radial_movingOffsets l (fun n ↦ (W n:ℝ))
    (fun n ↦ Nat.cast_nonneg _) a d Z hZ μ U κ' ρ eS hAV hKm hKp hKt hKa
      hUmass hAng' Edecay hDecay hTail₀ hRetained.2

end NHBandPoisson
