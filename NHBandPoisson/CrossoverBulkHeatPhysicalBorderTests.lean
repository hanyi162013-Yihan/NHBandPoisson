module

public import NHBandPoisson.CrossoverBulkHeatScalarJointPathTests
public import NHBandPoisson.CrossoverBulkPhysicalBorderProbability
public import NHBandPoisson.CrossoverBulkPhysicalBorderMeasurable
public import NHBandPoisson.CrossoverBulkSampledPathTests
public import NHBandPoisson.CrossoverRetainedScalarMarkedReplacement
public import NHBandPoisson.CrossoverRetainedScalarMarginalReplacement
public import NHBandPoisson.CrossoverBulkScalarAnchorTransport

/-! Bounded tests of the calibrated physical border under the signed
bulk reference converge to the center response at effective time. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)
local notation "PositivePath" => (C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ))
local notation "CompactPath" => C(unitInterval,EuclideanSpace ℂ (F×F))

set_option maxHeartbeats 5500000 in
theorem exists_crossoverBulkHeatScalarFactor_physical_border_tests_with_marks_all_anchors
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
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    let T : ℝ := τ/(2*(1-‖a₀‖^2)/3)
    let hT : 0<T := div_pos hτ (by linarith only [hA,hδ])
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ) (c : ℂ)
      (A : FiniteMeasure PositivePath) (B : ProbabilityMeasure CompactPath) (cP : ℝ≥0) (cU : ℝ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0<cP ∧ 0<cU ∧
      A=cP • (crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)).toFiniteMeasure ∧
      CrossoverBulkCompactChartData (k+1) l q εU ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ x ∂(B:Measure CompactPath),x∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ εP,0<εP → εP≤ε₀ → ∀ (u₀ : G),
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u₀) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let S (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) u₀ (Z n z.2.1) z.1
      let φ (n : ℕ) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase u₀ (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let γ (n : ℕ) (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
      let Y (n : ℕ) (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n x)
      let x (n : ℕ) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
      let R (n : ℕ) (z : Fin (l n)→X) := crossoverClosedTangentStatePath (k+1) (l n) (x n z)
      let Cut₁ n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ (1:G)) (Z n) (b n)
      let S₁ (n : ℕ) (z₀ : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z₀.2.2) (1:G) (Z n z₀.2.1) z₀.1
      (∀ n,MeasurableSet (Cut n)) ∧
      (∀ n,Measurable (w n)) ∧
      (∃ D≥(0:ℝ),∀ᶠ n in atTop,Integrable (fun x ↦ ((w n x).toReal)^2) (ν n) ∧
        (∫ x,((w n x).toReal)^2 ∂ν n)≤D) ∧
      (∃ C R₀ : ℝ≥0∞, C≠⊤ ∧ R₀≠⊤ ∧ ∀ᶠ n in atTop,
        ((μ n).withDensity (g n)) univ*((ν n).withDensity (w n)) univ≤C ∧
        ((ρ n).withDensity (d n)) univ≤R₀) ∧
      (∀ᶠ n in atTop,Integrable (fun z₀ ↦ (Cut₁ n).indicator (S₁ n) z₀-Complex.exp c)
        ((ρ n).withDensity (d n))) ∧
      Tendsto (fun n ↦ ∫ z₀,‖(Cut₁ n).indicator (S₁ n) z₀-Complex.exp c‖ ∂(ρ n).withDensity (d n))
        atTop (𝓝 0) ∧
      ∀ (z : ℕ→F→ℂ), (∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε) →
      ∀ (D A₁ : M), D.trace=0 → A₁.trace=0 →
      ∀ (ψ : (PositivePath×CompactPath)→ᵇℂ) (f : ℂ→ᵇℂ), UniformContinuous f →
      ∀ (ψn : ∀ n : ℕ, ((J[l n]→M)×(Ω n×(Fin (l n)→X)))→ℂ), (∀ n,Measurable (ψn n)) →
        ∀ J₀ : ℝ, (∀ n z,‖ψn n z‖≤J₀) →
        Tendsto (fun n ↦ ∫ z,‖ψn n z-ψ (R n z.2.2,Y n z.2.1)‖ ∂(ρ n).withDensity (d n))
          atTop (𝓝 0) →
      let Elim (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout u₀ (γ n z₀.2.1)) z₀.1 (W n) D A₁
      Tendsto (fun n ↦ ∫ z₀,
        ((v n z₀.2.1*ψn n z₀*φ n z₀.2.1)*f (P n z₀))*
          (Cut n).indicator (S n) z₀ ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            (ψ (x,y)*f (crossoverBlockEulerResponseDeterminant (Elim x y).1 (Elim x y).2))
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨ε,ε₀,ζ,Z,b,c,A,Aref,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,_,hcP,hcU,hAs,_,hAref,
      hChart,hBridge,hLoop,hTests⟩ :=
    exists_crossoverBulkHeatScalarFactor_moving_joint_path_tests (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hRatio hK
      (fun _ _ ↦ (1:G)) (fun _ ↦ measurable_const)
  refine ⟨ε,ε₀,ζ,Z,b,c,A,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAs.trans (congrArg (cP • ·) hAref),
    hChart,hBridge,hLoop,?_⟩
  intro εP hεP hCut u₀ Cut E g w p d S φ v γ Y x R Cut₁ S₁
  obtain ⟨hw,hSq,hChartMeas₁,hMassBounds,hIntegrable₁,hMean₁,hTest⟩ := hTests εP hεP hCut
  have hChartMeas n : MeasurableSet (Cut n) := by
    rw [show Cut n=crossoverBulkRetainedNormalizedChart (fun _ : Ω n ↦ u₀) (Z n) (b n) from rfl,
      crossoverBulkRetainedNormalizedChart_anchor_eq _ (fun _ : Ω n ↦ (1:G))]
    exact hChartMeas₁ n
  refine ⟨hChartMeas,hw,hSq,hMassBounds,hIntegrable₁.mono (fun _ hn ↦ hn.2),hMean₁,?_⟩
  obtain ⟨C,C₀,hC,hC₀,hMass⟩ := hMassBounds
  intro z hz D A₁ hDt hAt ψ f hf ψActual hψActual J₀ hJ₀ hNearActual Elim P
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hl₃ (n : ℕ) : 3≤l n+1 := by have := hSize n; dsimp [l]; omega
  have hW n : 0<W n := Nat.succ_pos _
  have hWr n : 0<(W n:ℝ) := by exact_mod_cast hW n
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hq : Tendsto q atTop (𝓝 (‖a₀‖^2)) := ha.norm.pow 2
  have hqr n : q n≤1-δ := by unfold q; linarith only [hBulk n]
  have hq₁ n : q n<1 := by linarith only [hqr n,hδ]
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (hWr n) (hq₁ n)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) (k+1)) :=
    fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let μ' n := (μ n).withDensity (g n)
  let ν' n := (ν n).withDensity (w n)
  let κ' n := (κ n).withDensity (p n)
  let ρ' n := (ρ n).withDensity (d n)
  let : ∀ n,SFinite (ν' n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (κ' n) := fun _ ↦ Measure.withDensity.instSFinite
  have hg n : Measurable (g n) := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
  have hp n : Measurable (p n) := measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _
  have hProd n : ρ' n=(μ' n).prod ((ν' n).prod (κ' n)) := by
    have hwp : Measurable (fun z₀ : Ω n×(Fin (l n)→X) ↦ w n z₀.1*p n z₀.2) :=
      ((hw n).comp measurable_fst).mul ((hp n).comp measurable_snd)
    change (ρ n).withDensity (d n)=((μ n).withDensity (g n)).prod (((ν n).withDensity (w n)).prod (κ' n))
    rw [prod_withDensity (hw n) (hp n)]
    exact (prod_withDensity (hg n) hwp).symm
  let gUP n (p₀ : Ω n×(Fin (l n)→X)) := w n p₀.1*p n p₀.2
  have hgUP n : Measurable (gUP n) := ((hw n).comp measurable_fst).mul ((hp n).comp measurable_snd)
  have hTransfer (n : ℕ) := crossoverBulkRetainedScalar_anchor_transport (k:=k) (l:=l n)
    ((ν n).prod (κ n)) (W n) (W n) u₀ (a n) (gUP n) (hgUP n) (Z n) (b n)
  have hIntegrable : ∀ᶠ n in atTop,(ρ' n) univ≠⊤ ∧
      Integrable (fun z₀ ↦ (Cut n).indicator (S n) z₀-Complex.exp c) (ρ' n) :=
    hIntegrable₁.mono fun n hn ↦ ⟨hn.1,((hTransfer n).1 (Complex.exp c)).mp hn.2⟩
  have hMean : Tendsto (fun n ↦ ∫ z₀,‖(Cut n).indicator (S n) z₀-Complex.exp c‖ ∂ρ' n) atTop (𝓝 0) :=
    hMean₁.congr fun n ↦ (hTransfer n).2.1 (Complex.exp c)
  have hTight (e : ℝ) (he : 0<e) := exists_crossoverBulkPositiveClipped_physicalFrameHeight_tube
    k q (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ sq_nonneg _) hqr hq l W hl hW hWide hτ hRat hK εP he
  let P' n (z₀ : E n) := crossoverCenterPhysicalSampledDeterminant (x n z₀.2.2) u₀ (γ n z₀.2.1)
    (W n*(1-q n)) D A₁
  have hClose₀ := tendsto_measure_crossoverBulkPhysicalBorderDeterminant_sub_sampled_on_retained
    l hl hl₃ a hδ hBulk z hz (fun n ↦ (W n:ℝ)) hWr hWide hRat D A₁ hDt hAt
    (fun _ _ ↦ u₀) Z b (fun n ↦ (hb n).le) hb₀ μ' ν' κ' (C:=C.toReal) ENNReal.toReal_nonneg
    (by simpa only [ENNReal.ofReal_toReal hC] using hMass.mono fun _ h ↦ h.1) hTight
  have hClose : ∀ e>0,Tendsto (fun n ↦ ρ' n {z₀ | z₀∈Cut n ∧ e<‖P n z₀-P' n z₀‖}) atTop (𝓝 0) := by
    intro e he
    exact (hClose₀ e he).congr fun n ↦ by rw [hProd n]
  let cN (n : ℕ) : ℂ := Real.sqrt (crossoverBrownianTime ((l n+1:ℝ)/(W n*(1-q n))))
  have hRat' : Tendsto (fun n ↦ (l n+1:ℝ)/(W n*(1-q n))) atTop (𝓝 (τ/(1-‖a₀‖^2))) := by
    have hne : 1-‖a₀‖^2≠0 := (hδ.trans_le hA).ne'
    exact (hRat.div (hq.const_sub 1) hne).congr fun n ↦ div_div _ _ _
  have hT₀ : crossoverBrownianTime (τ/(1-‖a₀‖^2))=T := by
    change 3*(τ/(1-‖a₀‖^2))/2=τ/(2*(1-‖a₀‖^2)/3)
    field_simp [(hδ.trans_le hA).ne']
  have hcN : Tendsto cN atTop (𝓝 (Real.sqrt T:ℂ)) := by
    unfold cN
    have hTlim : Tendsto (fun n ↦ crossoverBrownianTime ((l n+1:ℝ)/(W n*(1-q n)))) atTop (𝓝 T) := by
      rw [← hT₀]
      exact (hRat'.const_mul 3).div_const 2
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hTlim)
  let _ : NeZero (Fintype.card ((F×F)⊕(F×F))) := ⟨Fintype.card_ne_zero⟩
  let I n (z₀ : PositivePath×CompactPath) := crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A₁)
    (cN n) (crossoverPhysicalStateGram (l n) z₀.1) z₀.2
  let ψn n (z₀ : PositivePath×CompactPath) :=
    ψ z₀*f (crossoverBlockEulerSampledDeterminant (l n) (I n z₀).1 (I n z₀).2)
  obtain ⟨ψ₀,hψ₀,hCont,hBound,hNear⟩ := crossoverBulkSampledPathTests_approximate l hl u₀
    (crossoverTensorSource D A₁) cN (Real.sqrt T:ℂ) hcN ψ f
  have hCenter₁ := hTest ψ₀ ψn (fun n ↦ (hCont n).measurable) (‖ψ‖*‖f‖) (by positivity) hBound hNear
  have hCenterM (n : ℕ) := (hTransfer n).2.2 (fun p₀ ↦
    (v n p₀.1*ψn n (R n p₀.2,Y n p₀.1))*φ n p₀.1)
  have hCenter : Tendsto (fun n ↦ ∫ z₀,((v n z₀.2.1*ψn n (R n z₀.2.2,Y n z₀.2.1))*
      φ n z₀.2.1)*(Cut n).indicator (S n) z₀ ∂ρ' n)
      atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
        (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*ψ₀ (x,y)
          ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
    refine hCenter₁.congr fun n ↦ ?_
    refine Eq.trans ?_ (hCenterM n)
    apply integral_congr_ae
    exact .of_forall fun z₀ ↦ by
      simp only [φ,crossoverBulkScalarAngularPhase_anchor_eq (1:G) u₀] <;> rfl
  have hY n : Measurable (Y n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
    (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
  have hR n : Measurable (R n) := (measurable_crossoverClosedTangentStatePath _ _).comp (x n).measurable
  have hγ n : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hP n : Measurable (P n) := measurable_crossoverBulkPhysicalBorderDeterminant_joint
    ((x n).measurable.comp (measurable_snd.comp measurable_snd))
    ((measurable_ginibreClosedHeightReadout (l n)).comp
      (measurable_const.prodMk ((hγ n).comp (measurable_fst.comp measurable_snd))))
    measurable_fst (W n) (a n) (hq₁ n) (z n) measurable_const measurable_const
  let Path n (z₀ : E n) := (R n z₀.2.2,Y n z₀.2.1)
  have hPath n : Measurable (Path n) := ((hR n).comp (measurable_snd.comp measurable_snd)).prodMk
    ((hY n).comp (measurable_fst.comp measurable_snd))
  have hI n : Continuous (I n) := (continuous_crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A₁)).comp
    (continuous_const.prodMk (((continuous_crossoverPhysicalStateGram (l n)).comp continuous_fst).prodMk continuous_snd))
  have hP' n : Measurable (P' n) := by
    let N := Fintype.card ((F×F)⊕(F×F))
    let Q := C(unitInterval,Matrix (Fin N) (Fin N) ℂ)
    have hResp : Continuous (fun z : Q×Q ↦ crossoverBlockEulerSampledDeterminant (l n) z.1 z.2) :=
      continuous_crossoverBlockEulerSampledDeterminant (l n)
    change Measurable (fun z₀ : E n ↦
      crossoverBlockEulerSampledDeterminant (l n) (I n (Path n z₀)).1 (I n (Path n z₀)).2)
    exact (hResp.comp (hI n)).measurable.comp (hPath n)
  have hv n : Measurable (v n) := (measurable_compactPhaseCharacter 1).comp
    (Complex.measurable_im.comp ((measurable_ginibreCyclicOrdinaryAngularAction _ _ _).comp
      (measurable_crossoverCenterAngularChartMatrix (hZ n))))
  have hφ n : Measurable (φ n) := Complex.continuous_exp.measurable.comp
    (measurable_crossoverBulkScalarAngularPhase_comp (k:=k) (l:=l n) measurable_const (hZ n))
  let weight n (z₀ : E n) := v n z₀.2.1*ψ (Path n z₀)*φ n z₀.2.1
  have hWeight n : Measurable (weight n) :=
    (((hv n).comp (measurable_fst.comp measurable_snd)).mul (ψ.continuous.measurable.comp (hPath n))).mul
      ((hφ n).comp (measurable_fst.comp measurable_snd))
  have hWB n z₀ : ‖weight n z₀‖≤‖ψ‖ := by
    unfold weight φ
    rw [norm_mul,norm_mul,norm_compactPhaseCharacter,one_mul,
      norm_exp_crossoverBulkScalarAngularPhase,mul_one]
    exact ψ.norm_coe_le_norm _
  have hError := tendsto_integral_crossoverRetainedScalarMarkedTest_sub_zero ρ' hC₀
    (hMass.mono fun _ h ↦ h.2) Cut hChartMeas S (Complex.exp c) hIntegrable hMean
    P P' weight hP hP' hWeight (norm_nonneg _) hWB hClose f hf
  have hCenter' : Tendsto (fun n ↦ ∫ z₀,(weight n z₀*f (P' n z₀))*(Cut n).indicator (S n) z₀ ∂ρ' n)
      atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
        (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
          (ψ (x,y)*f (crossoverBlockEulerResponseDeterminant (Elim x y).1 (Elim x y).2))
          ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
    simp only [hψ₀] at hCenter
    refine hCenter.congr fun n ↦ integral_congr_ae (.of_forall fun z₀ ↦ ?_)
    change (v n z₀.2.1 * (ψ (Path n z₀)*f (P' n z₀)))*φ n z₀.2.1*(Cut n).indicator (S n) z₀=_
    unfold weight
    ring
  have hBase := hError.add hCenter'
  simp only [sub_add_cancel,zero_add] at hBase
  let vActual n (z₀ : E n) := v n z₀.2.1*ψActual n z₀*φ n z₀.2.1
  let err n (z₀ : E n) := v n z₀.2.1*(ψActual n z₀-ψ (Path n z₀))*φ n z₀.2.1*f (P n z₀)
  have hvActual n : Measurable (vActual n) := by
    unfold vActual
    exact (((hv n).comp (measurable_fst.comp measurable_snd)).mul (hψActual n)).mul
      ((hφ n).comp (measurable_fst.comp measurable_snd))
  have hErrMeas n : Measurable (err n) := by
    unfold err
    exact ((((hv n).comp (measurable_fst.comp measurable_snd)).mul
      ((hψActual n).sub (ψ.continuous.measurable.comp (hPath n)))).mul
      ((hφ n).comp (measurable_fst.comp measurable_snd))).mul (f.continuous.measurable.comp (hP n))
  have hErrBound n z₀ : ‖err n z₀‖≤‖ψActual n z₀-ψ (Path n z₀)‖*‖f‖ := by
    unfold err φ
    rw [norm_mul,norm_mul,norm_mul,norm_compactPhaseCharacter,one_mul,
      norm_exp_crossoverBulkScalarAngularPhase,mul_one]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  have hErrB n z₀ : ‖err n z₀‖≤(J₀+‖ψ‖)*‖f‖ :=
    (hErrBound n z₀).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (hJ₀ n z₀) (ψ.norm_coe_le_norm _))) (norm_nonneg _))
  have hL1 : Tendsto (fun n ↦ ∫ z₀,‖err n z₀‖ ∂ρ' n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
      (by simpa only [zero_mul] using hNearActual.mul_const ‖f‖)
    filter_upwards [hIntegrable] with n hn
    let : IsFiniteMeasure (ρ' n) := ⟨hn.1.lt_top⟩
    have hNearInt : Integrable (fun z₀ ↦ ‖ψActual n z₀-ψ (Path n z₀)‖) (ρ' n) :=
      (integrable_const (J₀+‖ψ‖)).mono'
        (((hψActual n).sub (ψ.continuous.measurable.comp (hPath n))).norm).aestronglyMeasurable
        (.of_forall fun z₀ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hJ₀ n z₀) (ψ.norm_coe_le_norm _)))
    have hI : Integrable (fun z₀ ↦ ‖err n z₀‖) (ρ' n) :=
      (integrable_const ((J₀+‖ψ‖)*‖f‖)).mono' (hErrMeas n).norm.aestronglyMeasurable
        (.of_forall fun z₀ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hErrB n z₀)
    exact (integral_mono hI (hNearInt.mul_const ‖f‖) (hErrBound n)).trans_eq (integral_mul_const _ _)
  have hActual := tendsto_integral_crossoverRetainedScalar_mul_error_zero ρ'
    (fun n ↦ (Cut n).indicator (S n)) err (Complex.exp c) hIntegrable hMean hErrMeas hErrB hL1
  have hOut := hActual.add hBase
  rw [zero_add] at hOut
  refine hOut.congr' ?_
  filter_upwards [hIntegrable] with n hn
  let : IsFiniteMeasure (ρ' n) := ⟨hn.1.lt_top⟩
  let s := (Cut n).indicator (S n)
  have hS : Integrable s (ρ' n) := by
    have hi := hn.2.add (integrable_const (Complex.exp c))
    have heq : (fun z ↦ s z-Complex.exp c)+(fun _ ↦ Complex.exp c)=s :=
      funext fun z ↦ sub_add_cancel _ _
    rwa [heq] at hi
  have hI (p : E n→ℂ) (hp : Measurable p) {Q : ℝ} (hQ : ∀ z,‖p z‖≤Q) :
      Integrable (fun z ↦ p z*s z) (ρ' n) :=
    (hS.norm.const_mul Q).mono' (hp.aestronglyMeasurable.mul hS.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hQ z) (norm_nonneg _))
  have hIP : Integrable (fun z ↦ (weight n z*f (P n z))*s z) (ρ' n) := by
    refine hI _ ((hWeight n).mul (f.continuous.measurable.comp (hP n))) (Q:=‖ψ‖*‖f‖) fun z ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (hWB n z) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  change (∫ z,err n z*s z ∂ρ' n)+(∫ z,(weight n z*f (P n z))*s z ∂ρ' n)=_
  rw [← integral_add (hI _ (hErrMeas n) (hErrB n)) hIP]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change err n z*s z+(weight n z*f (P n z))*s z=(vActual n z*f (P n z))*s z
    unfold err weight vActual
    simp only [mul_sub,sub_mul,sub_add_cancel]

set_option maxHeartbeats 5500000 in
theorem exists_crossoverBulkHeatScalarFactor_physical_border_tests_with_marks
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) (u₀ : G) :
    let l n := 1+L n
    let W n := r n+1
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    let T : ℝ := τ/(2*(1-‖a₀‖^2)/3)
    let hT : 0<T := div_pos hτ (by linarith only [hA,hδ])
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ) (c : ℂ)
      (A : FiniteMeasure PositivePath) (B : ProbabilityMeasure CompactPath) (cP : ℝ≥0) (cU : ℝ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0<cP ∧ 0<cU ∧
      A=cP • (crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)).toFiniteMeasure ∧
      CrossoverBulkCompactChartData (k+1) l q εU ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ x ∂(B:Measure CompactPath),x∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ εP,0<εP → εP≤ε₀ →
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u₀) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let S (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) u₀ (Z n z.2.1) z.1
      let φ (n : ℕ) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase u₀ (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let γ (n : ℕ) (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
      let Y (n : ℕ) (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n x)
      let x (n : ℕ) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
      let R (n : ℕ) (z : Fin (l n)→X) := crossoverClosedTangentStatePath (k+1) (l n) (x n z)
      (∀ n,MeasurableSet (Cut n)) ∧
      (∀ n,Measurable (w n)) ∧
      (∃ D≥(0:ℝ),∀ᶠ n in atTop,Integrable (fun x ↦ ((w n x).toReal)^2) (ν n) ∧
        (∫ x,((w n x).toReal)^2 ∂ν n)≤D) ∧
      (∃ C R₀ : ℝ≥0∞, C≠⊤ ∧ R₀≠⊤ ∧ ∀ᶠ n in atTop,
        ((μ n).withDensity (g n)) univ*((ν n).withDensity (w n)) univ≤C ∧
        ((ρ n).withDensity (d n)) univ≤R₀) ∧
      ∀ (z : ℕ→F→ℂ), (∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε) →
      ∀ (D A₁ : M), D.trace=0 → A₁.trace=0 →
      ∀ (ψ : (PositivePath×CompactPath)→ᵇℂ) (f : ℂ→ᵇℂ), UniformContinuous f →
      ∀ (ψn : ∀ n : ℕ, ((J[l n]→M)×(Ω n×(Fin (l n)→X)))→ℂ), (∀ n,Measurable (ψn n)) →
        ∀ J₀ : ℝ, (∀ n z,‖ψn n z‖≤J₀) →
        Tendsto (fun n ↦ ∫ z,‖ψn n z-ψ (R n z.2.2,Y n z.2.1)‖ ∂(ρ n).withDensity (d n))
          atTop (𝓝 0) →
      let Elim (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout u₀ (γ n z₀.2.1)) z₀.1 (W n) D A₁
      Tendsto (fun n ↦ ∫ z₀,
        ((v n z₀.2.1*ψn n z₀*φ n z₀.2.1)*f (P n z₀))*
          (Cut n).indicator (S n) z₀ ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            (ψ (x,y)*f (crossoverBlockEulerResponseDeterminant (Elim x y).1 (Elim x y).2))
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨ε,ε₀,ζ,Z,b,c,A,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hB,hLoop,h⟩ :=
    exists_crossoverBulkHeatScalarFactor_physical_border_tests_with_marks_all_anchors (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  refine ⟨ε,ε₀,ζ,Z,b,c,A,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hB,hLoop,?_⟩
  intro εP hεP hCut
  obtain ⟨hCut',hw,hSq,hMass,_,_,hTests⟩ := h εP hεP hCut u₀
  exact ⟨hCut',hw,hSq,hMass,hTests⟩

set_option maxHeartbeats 5500000 in
theorem exists_crossoverBulkHeatScalarFactor_physical_border_tests
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) (u₀ : G) :
    let l n := 1+L n
    let W n := r n+1
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    let T : ℝ := τ/(2*(1-‖a₀‖^2)/3)
    let hT : 0<T := div_pos hτ (by linarith only [hA,hδ])
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ) (c : ℂ)
      (A : FiniteMeasure PositivePath) (B : ProbabilityMeasure CompactPath) (cP : ℝ≥0) (cU : ℝ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0<cP ∧ 0<cU ∧
      A=cP • (crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)).toFiniteMeasure ∧
      CrossoverBulkCompactChartData (k+1) l q εU ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ x ∂(B:Measure CompactPath),x∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ εP,0<εP → εP≤ε₀ →
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u₀) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let S (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) u₀ (Z n z.2.1) z.1
      let φ (n : ℕ) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase u₀ (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let γ (n : ℕ) (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
      let Y (n : ℕ) (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n x)
      let x (n : ℕ) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
      let R (n : ℕ) (z : Fin (l n)→X) := crossoverClosedTangentStatePath (k+1) (l n) (x n z)
      ∀ (z : ℕ→F→ℂ), (∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε) →
      ∀ (D A₁ : M), D.trace=0 → A₁.trace=0 →
      ∀ (ψ : (PositivePath×CompactPath)→ᵇℂ) (f : ℂ→ᵇℂ), UniformContinuous f →
      let Elim (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout u₀ (γ n z₀.2.1)) z₀.1 (W n) D A₁
      Tendsto (fun n ↦ ∫ z₀,
        ((v n z₀.2.1*ψ (R n z₀.2.2,Y n z₀.2.1)*φ n z₀.2.1)*f (P n z₀))*
          (Cut n).indicator (S n) z₀ ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            (ψ (x,y)*f (crossoverBlockEulerResponseDeterminant (Elim x y).1 (Elim x y).2))
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨ε,ε₀,ζ,Z,b,c,A,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hB,hLoop,hTest⟩ :=
    exists_crossoverBulkHeatScalarFactor_physical_border_tests_with_marks (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio u₀ hK
  refine ⟨ε,ε₀,ζ,Z,b,c,A,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hB,hLoop,?_⟩
  intro εP hεP hCut Cut E g w p d S φ v γ Y x R z hz D A₁ hDt hAt ψ f hf Elim P
  let ψn n (z₀ : E n) := ψ (R n z₀.2.2,Y n z₀.2.1)
  have hY n : Measurable (Y n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
    (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
  have hR n : Measurable (R n) := (measurable_crossoverClosedTangentStatePath _ _).comp (x n).measurable
  have hψn n : Measurable (ψn n) := ψ.continuous.measurable.comp
    (((hR n).comp (measurable_snd.comp measurable_snd)).prodMk
      ((hY n).comp (measurable_fst.comp measurable_snd)))
  exact (hTest εP hεP hCut).2.2.2.2 z hz D A₁ hDt hAt ψ f hf ψn hψn ‖ψ‖
    (fun _ _ ↦ ψ.norm_coe_le_norm _) (by
      change Tendsto (fun n ↦ ∫ z₀,‖ψn n z₀-ψ (R n z₀.2.2,Y n z₀.2.1)‖
        ∂(ρ n).withDensity (d n)) atTop (𝓝 0)
      simpa only [ψn,sub_self,norm_zero,integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0)))

end NHBandPoisson
