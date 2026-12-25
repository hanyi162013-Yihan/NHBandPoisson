module

public import NHBandPoisson.CrossoverBulkHeatRawSchurHaarTests
public import NHBandPoisson.CrossoverSpatialCompactPinComparison

/-! The exact source limit can be integrated over any finite strict
Schur measure, in particular Lebesgue measure on a bounded domain. -/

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

set_option maxHeartbeats 8300000 in
theorem exists_crossoverBulkHeat_rawSchurSource_strict_haar_border_tests_common_factor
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
      ∀ (d₀ : F→ℂ) (hd₀ : (Matrix.diagonal d₀).trace=0),
      ∃ εMax e : ℝ,0<εMax ∧ εMax≤ε₀ ∧ 0<e ∧ e≤εU ∧
      ∀ εP : ℝ,0<εP → εP≤εMax →
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let H := complexUnitaryHaar F
      let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u) (Z n) (b n)
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let N n := (ρ n).withDensity (d n)
      let source (s : FlagLowerEntry (k+1)→ℂ) := schurFlagUpperOfSpectral d₀ s
      let Elim (s : FlagLowerEntry (k+1)→ℂ) (u : G) (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u (crossoverTensorSource (Matrix.diagonal d₀) (source s)) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      (∀ n,Measurable (w n)) ∧
      (∃ mass : ℝ≥0∞,mass≠⊤ ∧ ∀ᶠ n in atTop,((ν n).withDensity (w n)) univ≤mass) ∧ (∀ n,MeasurableSet (Cut n 1)) ∧
      Tendsto (fun n ↦ (N n) ((Cut n 1)ᶜ)) atTop (𝓝 0) ∧
      (∃ K : ℝ≥0∞,K≠⊤ ∧ ∀ᶠ n in atTop,∀ u : G,
        let C : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
        let γ (y : Ω n) := crossoverCompactDecodedChartIncrements (Z n y)
        let U := C.indicator (fun y ↦ Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ y) 0 i.val)))
        (∫⁻ y,‖U y‖ₑ^4 ∂(ν n).withDensity (w n))≤K) ∧
      (∃ R U P K : ℝ≥0∞,R≠⊤ ∧ U≠⊤ ∧ P≠⊤ ∧ K≠⊤ ∧
        let μ' n := (μ n).withDensity (g n)
        let ν' n := (ν n).withDensity (w n)
        let κ' n := (κ n).withDensity (p n)
        ∀ᶠ n in atTop,(μ' n) univ≤R ∧ (ν' n) univ≤U ∧ (κ' n) univ≤P ∧ ∀ u : G,
          (∫⁻ z,‖(Cut n u).indicator
            (fun z₀ ↦ crossoverBulkNormalizedScalarFactor (a n)
              (ginibreFrameCloseCoordinates z₀.2.2) u (Z n z₀.2.1) z₀.1) z‖ₑ^2
              ∂(μ' n).prod ((ν' n).prod (κ' n)))≤K) ∧
      ∀ (η : Measure (FlagLowerEntry (k+1)→ℂ)) [IsFiniteMeasure η],
      ∀ (f : ℂ→ᵇℂ),UniformContinuous f →
      let I (n : ℕ) (p₀ : (FlagLowerEntry (k+1)→ℂ)×(G×E n)) :=
        crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d₀ (source p₀.1) f p₀.2
      let limit (s : FlagLowerEntry (k+1)→ℂ) :=
        ∫ u,Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x₀,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            ((crossoverSourceCompactAnchoredOrbitalWeight u (Matrix.diagonal d₀) y*
              crossoverSourcePositiveContinuumWeight (source s) x₀)*
              f (crossoverBlockEulerResponseDeterminant (Elim s u x₀ y).1 (Elim s u x₀ y).2))
              ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)) ∂H
      (∀ᶠ n in atTop,Integrable (I n) (η.prod (H.prod (N n)))) ∧
        Tendsto (fun n ↦ ∫ p₀,I n p₀ ∂η.prod (H.prod (N n))) atTop (𝓝 (∫ s,limit s ∂η)) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,
      H⟩ :=
    exists_crossoverBulkHeat_rawSchurSource_haar_border_tests_common_factor
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  refine ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,?_⟩
  intro d₀ hd₀
  obtain ⟨εMax,e,hεMax,hεMax₀,he,heεU,hControls⟩ := H d₀ hd₀
  refine ⟨εMax,e,hεMax,hεMax₀,he,heεU,?_⟩
  intro εP hεP hεPMax w E H Cut g p d N source Elim
  obtain ⟨hw,hMass,hMom,hCut,hExit,hScalar,⟨K,hK₀⟩,hTests⟩ := hControls εP hεP hεPMax
  refine ⟨hw,hMass,hCut,hExit,hMom,hScalar,?_⟩
  intro η hη f hf I limit
  have hSource : Measurable source := continuous_schurFlagUpperOfSpectral.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hTrace s : (source s).trace=0 := (trace_schurFlagUpperOfSpectral k d₀ s).trans hd₀
  have hI n : Measurable (I n) := measurable_crossoverBulkRawSchurMark_joint (Z n) (hZ n)
    (b n) (W n) (a n) (by linarith only [hδ,hBulk n]) d₀ source hSource f f.continuous.measurable (hCut n)
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (by dsimp [W]; positivity)
    (by unfold q; linarith only [hδ,hBulk n])
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) (k+1)) :=
    fun _ ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : ∀ n,SFinite (N n) := fun _ ↦ Measure.withDensity.instSFinite
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  let : ∀ n,SFinite (H.prod (N n)) := fun _ ↦ inferInstanceAs (SFinite (Measure.prod _ _))
  exact eventually_integrable_and_tendsto_crossoverIntegratedSectionLimit η (fun n ↦ H.prod (N n)) I hI limit
    (hK₀.mono fun n hn s ↦ hn (source s) (hTrace s) f)
    (.of_forall fun s ↦ (hTests (source s) (hTrace s) f hf).2)

set_option maxHeartbeats 8300000 in
theorem exists_crossoverBulkHeat_rawSchurSource_strict_haar_border_tests
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d₀ : F→ℂ) (hd₀ : (Matrix.diagonal d₀).trace=0) :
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
      ∃ εMax e : ℝ,0<εMax ∧ εMax≤ε₀ ∧ 0<e ∧ e≤εU ∧
      ∀ εP : ℝ,0<εP → εP≤εMax →
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let H := complexUnitaryHaar F
      let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u) (Z n) (b n)
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let N n := (ρ n).withDensity (d n)
      let source (s : FlagLowerEntry (k+1)→ℂ) := schurFlagUpperOfSpectral d₀ s
      let Elim (s : FlagLowerEntry (k+1)→ℂ) (u : G) (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u (crossoverTensorSource (Matrix.diagonal d₀) (source s)) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      (∀ n,Measurable (w n)) ∧
      (∃ mass : ℝ≥0∞,mass≠⊤ ∧ ∀ᶠ n in atTop,((ν n).withDensity (w n)) univ≤mass) ∧ (∀ n,MeasurableSet (Cut n 1)) ∧
      Tendsto (fun n ↦ (N n) ((Cut n 1)ᶜ)) atTop (𝓝 0) ∧
      (∃ K : ℝ≥0∞,K≠⊤ ∧ ∀ᶠ n in atTop,∀ u : G,
        let C : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
        let γ (y : Ω n) := crossoverCompactDecodedChartIncrements (Z n y)
        let U := C.indicator (fun y ↦ Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ y) 0 i.val)))
        (∫⁻ y,‖U y‖ₑ^4 ∂(ν n).withDensity (w n))≤K) ∧
      ∀ (η : Measure (FlagLowerEntry (k+1)→ℂ)) [IsFiniteMeasure η],
      ∀ (f : ℂ→ᵇℂ),UniformContinuous f →
      let I (n : ℕ) (p₀ : (FlagLowerEntry (k+1)→ℂ)×(G×E n)) :=
        crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d₀ (source p₀.1) f p₀.2
      let limit (s : FlagLowerEntry (k+1)→ℂ) :=
        ∫ u,Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x₀,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            ((crossoverSourceCompactAnchoredOrbitalWeight u (Matrix.diagonal d₀) y*
              crossoverSourcePositiveContinuumWeight (source s) x₀)*
              f (crossoverBlockEulerResponseDeterminant (Elim s u x₀ y).1 (Elim s u x₀ y).2))
              ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)) ∂H
      (∀ᶠ n in atTop,Integrable (I n) (η.prod (H.prod (N n)))) ∧
        Tendsto (fun n ↦ ∫ p₀,I n p₀ ∂η.prod (H.prod (N n))) atTop (𝓝 (∫ s,limit s ∂η)) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,Hme⟩ := exists_crossoverBulkHeat_rawSchurSource_strict_haar_border_tests_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  refine ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,?_⟩
  obtain ⟨εMax,e,hεMax,hεMax',he,heU,hMe⟩ := Hme d₀ hd₀
  refine ⟨εMax,e,hεMax,hεMax',he,heU,?_⟩
  intro εP hεP hεP'
  obtain ⟨hw,hM,hCut,hExit,hU,_,hTests⟩ := hMe εP hεP hεP'
  exact ⟨hw,hM,hCut,hExit,hU,hTests⟩

end NHBandPoisson
