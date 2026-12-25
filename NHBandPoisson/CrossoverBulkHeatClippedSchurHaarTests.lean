module

public import NHBandPoisson.CrossoverBulkHeatClippedSchurSourceTests
public import NHBandPoisson.CrossoverBulkHaarSchurMeasurable
public import NHBandPoisson.CrossoverBulkRadialRatioAllAnchors
public import NHBandPoisson.CrossoverBulkRetainedHaarTests

/-! The signed retained bulk limit integrates over the initial
Haar unitary with the exact microscopic radial determinant ratio. -/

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

set_option maxHeartbeats 12000000 in
theorem exists_crossoverBulkHeat_clippedSchurSource_haar_border_tests_common_factor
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
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      (∀ n,Measurable (w n)) ∧
      (∃ K : ℝ≥0∞,K≠⊤ ∧ ∀ᶠ n in atTop,(∫⁻ u,(w n u)^2 ∂ν n)≤K) ∧
      ∀ (d₀ : F→ℂ) (hd₀ : (Matrix.diagonal d₀).trace=0),
      ∃ εP₁ e₁ : ℝ,0<εP₁ ∧ εP₁≤ε₀ ∧ 0<e₁ ∧ e₁≤εU ∧
      ∀ εP>0,εP≤εP₁ → ∀ e>0,e≤e₁ →
      ∀ (A₁ : M),A₁.trace=0 →
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let H := complexUnitaryHaar F
      let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u) (Z n) (b n)
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let N n := (ρ n).withDensity (d n)
      let S (n : ℕ) (u : G) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) u (Z n z.2.1) z.1
      let φ (n : ℕ) (u : G) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase u (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let γ (n : ℕ) (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
      let x (n : ℕ) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
      let C (n : ℕ) : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
      let O (u : G) := crossoverSourceCompactAnchoredOrbitalWeight u (Matrix.diagonal d₀)
      let m := Real.exp (crossoverSourceCompactOrbitalCap (Matrix.diagonal d₀))
      let hm : 0<m := Real.exp_pos _
      let WU (n : ℕ) (u : G) (y : Ω n) := (C n).indicator (fun y' ↦
        crossoverComplexClip m hm (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y') 0 i.val)))) y
      let WP (n : ℕ) (z : Fin (l n)→X) := crossoverComplexClip 1 zero_lt_one
        (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A₁ (x n z)):ℂ)
      let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
      let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d₀ i
      let G₀ := crossoverSourcePositiveContinuumWeight A₁
      let Elim (u : G) (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u (crossoverTensorSource (Matrix.diagonal d₀) A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (u : G) (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout u (γ n z₀.2.1)) z₀.1 (W n) (Matrix.diagonal d₀) A₁
      let GR n (u : G) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ u) (Z n) (a n)
      let Q (n : ℕ) (u : G) (z₀ : E n) := GR n u (z n) z₀/GR n u (fun _ ↦ a n) z₀
      let Mark (n : ℕ) (R : G×E n→ℂ) (f : ℂ→ᵇℂ) (p₀ : G×E n) :=
        ((v n p₀.2.2.1*(R p₀*(WU n p₀.1 p₀.2.2.1*WP n p₀.2.2.2))*φ n p₀.1 p₀.2.2.1)*f (P n p₀.1 p₀.2))
      (∀ n,MeasurableSet (Cut n 1)) ∧
      Tendsto (fun n ↦ (N n) ((Cut n 1)ᶜ)) atTop (𝓝 0) ∧
      ∀ (f : ℂ→ᵇℂ), UniformContinuous f →
      let I (n : ℕ) (p₀ : G×E n) := Mark n (fun p₁ ↦ Q n p₁.1 p₁.2) f p₀*
        (Cut n p₀.1).indicator (S n p₀.1) p₀.2
      let limit (u : G) := Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
        (∫ x₀,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
          ((O u y*G₀ x₀)*f (crossoverBlockEulerResponseDeterminant (Elim u x₀ y).1 (Elim u x₀ y).2))
          ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath))
      (∀ᶠ n in atTop,Integrable (I n) (H.prod (N n))) ∧
        Tendsto (fun n ↦ ∫ p₀,I n p₀ ∂H.prod (N n)) atTop (𝓝 (∫ u,limit u ∂H)) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,
      hw₀,hW₂,H⟩ :=
    exists_crossoverBulkHeat_clippedSchurSource_border_tests_all_anchors_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk
      r L hr hL hSize hRatio hK
  refine ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,
      hw₀,hW₂,?_⟩
  intro d₀ hd₀
  obtain ⟨εP₁,e₁,hεP₁,hεP₁ε₀,he₁,he₁εU,hTests⟩ := H d₀ hd₀
  refine ⟨εP₁,e₁,hεP₁,hεP₁ε₀,he₁,he₁εU,?_⟩
  intro εP hεP hεP' e he he' A₁ hA₁ E H Cut g p d N S φ v γ x C O m hm WU WP σ z G₀ Elim P GR Q Mark
  let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
    ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
      (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
  have hTest u := hTests εP hεP hεP' e he he' A₁ hA₁ u (O u) m hm
    (fun l γ₀ ↦ crossoverSourceCompactAnchoredOrbitalWeight_eq_exp_of_interpolated u (Matrix.diagonal d₀) l γ₀)
    (fun y ↦ norm_crossoverSourceCompactAnchoredOrbitalWeight_le u (Matrix.diagonal d₀) y)
  obtain ⟨hCut,hExit,⟨K,hK₀⟩,_,_⟩ := hTest 1
  refine ⟨hCut,hExit,?_⟩
  intro f hf I limit
  let Qc (n : ℕ) (p₀ : G×E n) := crossoverComplexClip 2 (by norm_num) (Q n p₀.1 p₀.2)
  let Fc (n : ℕ) (p₀ : G×E n) := Mark n (Qc n) f p₀
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hl₃ (n : ℕ) : 3≤l n+1 := by have := hSize n; dsimp [l]; omega
  have hW n : 0<(W n:ℝ) := by dsimp [W]; positivity
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hUniform := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors
    (k:=k) l hl hl₃ a hδ hBulk d₀ hd₀ (fun n ↦ (W n:ℝ)) hW hRat Z b (fun n ↦ (hb n).le) hb₀ zero_lt_one
  have hQexact : ∀ᶠ n in atTop,∀ u (z₀ : E n),z₀∈Cut n u → Qc n (u,z₀)=Q n u z₀ := by
    filter_upwards [hUniform] with n hn u z₀ hz
    have h := (hn u z₀ hz).2.2
    change ‖Q n u z₀-1‖<1 at h
    apply crossoverComplexClip_eq_self_of_norm_le (by norm_num)
    calc
      ‖Q n u z₀‖ = ‖(Q n u z₀-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖Q n u z₀-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith only [h]
  have hη n : 0<t n := crossoverBulkCompactHeatStep_pos (hW n)
    (by unfold q; linarith only [hδ,hBulk n])
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (hη n) _
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let η n := (ν n).prod (κ n)
  let : ∀ n,SFinite (η n) := fun _ ↦ inferInstanceAs (SFinite (Measure.prod _ _))
  let gp (n : ℕ) (z₀ : Ω n×(Fin (l n)→X)) := w n z₀.1*p n z₀.2
  have hw n : Measurable (w n) := hw₀ n
  have hgp n : Measurable (gp n) := ((hw n).comp measurable_fst).mul
    ((measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _).comp measurable_snd)
  have hγ n : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hM n : Measurable (Fc n) := by
    have hπ : Measurable (fun z₀ : G×E n ↦ z₀.2.2.1) := measurable_fst.comp
      (measurable_snd.comp measurable_snd)
    have hv : Measurable (v n) := (measurable_compactPhaseCharacter 1).comp
      (Complex.measurable_im.comp ((measurable_ginibreCyclicOrdinaryAngularAction _ _ _).comp
        (measurable_crossoverCenterAngularChartMatrix (hZ n))))
    have hφ : Measurable (fun z₀ : G×E n ↦ φ n z₀.1 z₀.2.2.1) := Complex.continuous_exp.measurable.comp
      (measurable_crossoverBulkScalarAngularPhase_comp (k:=k) (l:=l n) measurable_fst ((hZ n).comp hπ))
    have hQ : Measurable (Qc n) := (crossoverComplexClip 2 (by norm_num)).continuous.measurable.comp
      ((measurable_crossoverBulkPhysicalShiftedRadialDeterminant_joint_anchor (Z n) (hZ n) (a n) (z n)).div
        (measurable_crossoverBulkPhysicalShiftedRadialDeterminant_joint_anchor (Z n) (hZ n) (a n) (fun _ ↦ a n)))
    have hC : MeasurableSet (C n) := (measurableSet_ginibreAngularSmallStepChart e).inter
      ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
    have hWU : Measurable (fun z₀ : G×Ω n ↦ WU n z₀.1 z₀.2) := by
      change Measurable ((Prod.snd ⁻¹' C n).indicator (fun z₀ : G×Ω n ↦
        crossoverComplexClip m hm (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ z₀.1*ginibreGroupIntervalProduct (γ n z₀.2) 0 i.val)))))
      exact ((crossoverComplexClip m hm).continuous.measurable.comp (Complex.continuous_exp.measurable.comp
        (measurable_crossoverSchurShiftedRadialExponent_joint_anchor (γ n) (hγ n) (a n) d₀ (W n)))).indicator
        (measurable_snd hC)
    have hWP : Measurable (WP n) := (crossoverComplexClip 1 zero_lt_one).continuous.measurable.comp
      (Complex.continuous_ofReal.measurable.comp (((measurable_crossoverSourcePositiveShiftedExponent
        _ _ _ hA₁).exp).comp (x n).measurable))
    have hP : Measurable (fun z₀ : G×E n ↦ P n z₀.1 z₀.2) :=
      measurable_crossoverBulkPhysicalBorderDeterminant_joint_anchor (Z n) (hZ n) (W n) (a n)
        (by linarith only [hBulk n,hδ]) (z n) (Matrix.diagonal d₀) A₁
    exact ((((hv.comp hπ).mul (hQ.mul ((hWU.comp (measurable_fst.prodMk hπ)).mul
      (hWP.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).mul hφ).mul
      (f.continuous.measurable.comp hP))
  have hBound n (p₀ : G×E n) : ‖Fc n p₀‖≤(2*m)*‖f‖ := by
    have hWU : ‖WU n p₀.1 p₀.2.2.1‖≤m := by
      unfold WU
      by_cases h : p₀.2.2.1∈C n
      · rw [indicator_of_mem h]
        exact norm_crossoverComplexClip_le_radius hm _
      · rw [indicator_of_notMem h,norm_zero]
        exact hm.le
    have hWP : ‖WP n p₀.2.2.2‖≤1 := norm_crossoverComplexClip_le_radius zero_lt_one _
    have hQ : ‖Qc n p₀‖≤2 := norm_crossoverComplexClip_le_radius (by norm_num) _
    change ‖((v n p₀.2.2.1*(Qc n p₀*(WU n p₀.1 p₀.2.2.1*WP n p₀.2.2.2))*φ n p₀.1 p₀.2.2.1)*
      f (P n p₀.1 p₀.2))‖≤_
    simp only [norm_mul,show ‖v n p₀.2.2.1‖=1 from norm_compactPhaseCharacter _ _,
      show ‖φ n p₀.1 p₀.2.2.1‖=1 from norm_exp_crossoverBulkScalarAngularPhase _ _,one_mul,mul_one]
    refine mul_le_mul ?_ (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    have hb := mul_le_mul hWU hWP (norm_nonneg _) hm.le
    rw [mul_one] at hb
    exact mul_le_mul hQ hb (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  have hSame : ∀ᶠ n in atTop,∀ (u : G) (z₀ : E n),
      Fc n (u,z₀)*(Cut n u).indicator (S n u) z₀=I n (u,z₀) := by
    filter_upwards [hQexact] with n hn u z₀
    by_cases hz : z₀∈Cut n u
    · change Mark n (Qc n) f (u,z₀)*(Cut n u).indicator (S n u) z₀=_
      unfold Mark I
      rw [hn u z₀ hz]
    · change _*(Cut n u).indicator (S n u) z₀=_*(Cut n u).indicator (S n u) z₀
      simp only [indicator_of_notMem hz,mul_zero]
  have hSect u : Tendsto (fun n ↦ ∫ z₀,Fc n (u,z₀)*(Cut n u).indicator (S n u) z₀ ∂N n)
      atTop (𝓝 (limit u)) := by
    have h := (hTest u).2.2.2.2 f hf
    refine h.congr' ?_
    filter_upwards [hSame] with n hn
    apply integral_congr_ae
    exact .of_forall fun z₀ ↦ (hn u z₀).symm
  obtain ⟨hFI,hLim⟩ := tendsto_crossoverBulkRetainedHaar_of_section_limits l W a η gp hgp Z hZ b
    Fc hM (by positivity : 0≤(2*m)*‖f‖) hBound limit hCut hK₀ hSect
  have hSame' : ∀ᶠ n in atTop,(fun p₀ : G×E n ↦ Fc n p₀*
      (Cut n p₀.1).indicator (S n p₀.1) p₀.2)=I n :=
    hSame.mono fun n hn ↦ funext fun p₀ ↦ hn p₀.1 p₀.2
  refine ⟨?_,?_⟩
  · filter_upwards [hFI,hSame'] with n hn hEq
    simpa only [← hEq] using hn
  · refine hLim.congr' ?_
    filter_upwards [hSame'] with n hn
    exact congrArg (fun fun₀ : G×E n→ℂ ↦ ∫ p₀,fun₀ p₀ ∂H.prod (N n)) hn

set_option maxHeartbeats 12000000 in
theorem exists_crossoverBulkHeat_clippedSchurSource_haar_border_tests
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
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      (∀ n,Measurable (w n)) ∧
      (∃ K : ℝ≥0∞,K≠⊤ ∧ ∀ᶠ n in atTop,(∫⁻ u,(w n u)^2 ∂ν n)≤K) ∧
      ∃ εP₁ e₁ : ℝ,0<εP₁ ∧ εP₁≤ε₀ ∧ 0<e₁ ∧ e₁≤εU ∧
      ∀ εP>0,εP≤εP₁ → ∀ e>0,e≤e₁ →
      ∀ (A₁ : M),A₁.trace=0 →
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let H := complexUnitaryHaar F
      let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u) (Z n) (b n)
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let N n := (ρ n).withDensity (d n)
      let S (n : ℕ) (u : G) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) u (Z n z.2.1) z.1
      let φ (n : ℕ) (u : G) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase u (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let γ (n : ℕ) (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
      let x (n : ℕ) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
      let C (n : ℕ) : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
      let O (u : G) := crossoverSourceCompactAnchoredOrbitalWeight u (Matrix.diagonal d₀)
      let m := Real.exp (crossoverSourceCompactOrbitalCap (Matrix.diagonal d₀))
      let hm : 0<m := Real.exp_pos _
      let WU (n : ℕ) (u : G) (y : Ω n) := (C n).indicator (fun y' ↦
        crossoverComplexClip m hm (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y') 0 i.val)))) y
      let WP (n : ℕ) (z : Fin (l n)→X) := crossoverComplexClip 1 zero_lt_one
        (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A₁ (x n z)):ℂ)
      let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
      let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d₀ i
      let G₀ := crossoverSourcePositiveContinuumWeight A₁
      let Elim (u : G) (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u (crossoverTensorSource (Matrix.diagonal d₀) A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (u : G) (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout u (γ n z₀.2.1)) z₀.1 (W n) (Matrix.diagonal d₀) A₁
      let GR n (u : G) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ u) (Z n) (a n)
      let Q (n : ℕ) (u : G) (z₀ : E n) := GR n u (z n) z₀/GR n u (fun _ ↦ a n) z₀
      let Mark (n : ℕ) (R : G×E n→ℂ) (f : ℂ→ᵇℂ) (p₀ : G×E n) :=
        ((v n p₀.2.2.1*(R p₀*(WU n p₀.1 p₀.2.2.1*WP n p₀.2.2.2))*φ n p₀.1 p₀.2.2.1)*f (P n p₀.1 p₀.2))
      (∀ n,MeasurableSet (Cut n 1)) ∧
      Tendsto (fun n ↦ (N n) ((Cut n 1)ᶜ)) atTop (𝓝 0) ∧
      ∀ (f : ℂ→ᵇℂ), UniformContinuous f →
      let I (n : ℕ) (p₀ : G×E n) := Mark n (fun p₁ ↦ Q n p₁.1 p₁.2) f p₀*
        (Cut n p₀.1).indicator (S n p₀.1) p₀.2
      let limit (u : G) := Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
        (∫ x₀,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
          ((O u y*G₀ x₀)*f (crossoverBlockEulerResponseDeterminant (Elim u x₀ y).1 (Elim u x₀ y).2))
          ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath))
      (∀ᶠ n in atTop,Integrable (I n) (H.prod (N n))) ∧
        Tendsto (fun n ↦ ∫ p₀,I n p₀ ∂H.prod (N n)) atTop (𝓝 (∫ u,limit u ∂H)) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,hw₀,hW₂,Hme⟩ := exists_crossoverBulkHeat_clippedSchurSource_haar_border_tests_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  exact ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,hw₀,hW₂,Hme d₀ hd₀⟩

end NHBandPoisson
