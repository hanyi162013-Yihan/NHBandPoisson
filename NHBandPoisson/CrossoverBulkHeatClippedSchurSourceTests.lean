module

public import NHBandPoisson.CrossoverBulkHeatPhysicalBorderTests
public import NHBandPoisson.CrossoverBulkCompactSourceReplacement
public import NHBandPoisson.CrossoverBulkPositiveSourceReplacement
public import NHBandPoisson.CrossoverProductInsertionMean
public import NHBandPoisson.CrossoverBulkRetainedRadialMark
public import NHBandPoisson.CrossoverUniformInsertionMean
public import NHBandPoisson.CrossoverIntegratedSectionLimit
public import NHBandPoisson.CrossoverRetainedScalarChartMass

/-! The bounded physical border tests can retain both Schur source
insertions on the based compact chart. -/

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

set_option maxHeartbeats 14500000 in
theorem exists_crossoverBulkHeat_clippedSchurSource_border_tests_all_anchors_common_factor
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
      ∀ (A₁ : M),A₁.trace=0 → ∀ (u₀ : G) (O : CompactPath→ᵇℂ) (m : ℝ) (hm : 0<m),
      (∀ l (γ : J[l]→G),O (crossoverCompactBridgeInterpolatedPath l γ)=
        Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent u₀ (Matrix.diagonal d₀)
          (crossoverCompactBridgeInterpolatedPath l γ))) →
      (∀ y,‖O y‖≤m) →
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u₀) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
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
      let C (n : ℕ) : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
      let WU (n : ℕ) (u : Ω n) := (C n).indicator (fun y ↦
        crossoverComplexClip m hm (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u₀*ginibreGroupIntervalProduct (γ n y) 0 i.val)))) u
      let WP (n : ℕ) (z : Fin (l n)→X) := crossoverComplexClip 1 zero_lt_one
        (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A₁ (x n z)):ℂ)
      let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
      let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d₀ i
      let G₀ := crossoverSourcePositiveContinuumWeight A₁
      let Elim (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u₀ (crossoverTensorSource (Matrix.diagonal d₀) A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout u₀ (γ n z₀.2.1)) z₀.1 (W n) (Matrix.diagonal d₀) A₁
      let GR n := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ u₀) (Z n) (a n)
      let Q (n : ℕ) (z₀ : E n) := GR n (z n) z₀/GR n (fun _ ↦ a n) z₀
      let Cut₁ n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ (1:G)) (Z n) (b n)
      let S₁ (n : ℕ) (z₀ : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z₀.2.2) (1:G) (Z n z₀.2.1) z₀.1
      (∀ n,MeasurableSet (Cut₁ n)) ∧
      Tendsto (fun n ↦ ((ρ n).withDensity (d n)) ((Cut₁ n)ᶜ)) atTop (𝓝 0) ∧
      (∃ K : ℝ,∀ᶠ n in atTop,Integrable ((Cut₁ n).indicator (S₁ n)) ((ρ n).withDensity (d n)) ∧
        (∫ z₀,‖(Cut₁ n).indicator (S₁ n) z₀‖ ∂(ρ n).withDensity (d n))≤K) ∧
      (∀ᶠ n in atTop,∀ z₀∈Cut n,IsUnit (GR n (z n) z₀) ∧ IsUnit (GR n (fun _ ↦ a n) z₀)) ∧
      ∀ (f : ℂ→ᵇℂ), UniformContinuous f →
      Tendsto (fun n ↦ ∫ z₀,
        ((v n z₀.2.1*(Q n z₀*(WU n z₀.2.1*WP n z₀.2.2))*φ n z₀.2.1)*f (P n z₀))*
          (Cut n).indicator (S n) z₀ ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            ((O y*G₀ x)*f (crossoverBlockEulerResponseDeterminant (Elim x y).1 (Elim x y).2))
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨ε,ε₀,ζ,Z,b,c,A,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hBridge,hLoop,hTests⟩ :=
    exists_crossoverBulkHeatScalarFactor_physical_border_tests_with_marks_all_anchors (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  refine ⟨ε,ε₀,ζ,Z,b,c,A,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hBridge,hLoop,?_⟩
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hW n : 0<W n := Nat.succ_pos _
  have hWr n : 0<(W n:ℝ) := by exact_mod_cast hW n
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  have hRat' : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRat'
  have hq : Tendsto q atTop (𝓝 (‖a₀‖^2)) := ha.norm.pow 2
  have hq₀ : ‖a₀‖^2<1 := by linarith only [hA,hδ]
  have hRange n : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have ha' (n : ℕ) : ‖a n‖≤1 := le_of_sq_le_sq (by linarith only [hδ,hBulk n]) zero_le_one
  obtain ⟨εP₀,hεP₀,hPos⟩ := exists_tendsto_integral_crossoverBulkPositive_clipped_insert_sub_zero k a
    (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hRange n).2) hq l W hl hW hWide hτ hRat hK
  let εP₁ := min ε₀ εP₀
  have hεP₁ : 0<εP₁ := lt_min hε₀ hεP₀
  have hεP₁ε₀ : εP₁≤ε₀ := min_le_left _ _
  obtain ⟨_,hw,hSq,_,_,_,_⟩ := hTests εP₁ hεP₁ hεP₁ε₀ 1
  let w (n : ℕ) (u : Ω n) := {y | ∀ i,ginibreAngularStepEnergy (y i)<ε}.indicator (fun y ↦
    Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) u
  have hw₀ n u : 0≤w n u := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
  have hWeq n u : (ENNReal.ofReal (w n u)).toReal=w n u := ENNReal.toReal_ofReal (hw₀ n u)
  have hWmeas n : Measurable (w n) := by
    have h := (hw n).ennreal_toReal
    change Measurable (fun u ↦ (ENNReal.ofReal (w n u)).toReal) at h
    simpa only [hWeq] using h
  obtain ⟨K,hK₀,hsq⟩ := hSq
  have hW₂ : ∀ᶠ n in atTop,Integrable (fun u ↦ (w n u)^2) (ν n) ∧ (∫ u,(w n u)^2 ∂ν n)≤K := by
    filter_upwards [hsq] with n hn
    change Integrable (fun u ↦ (ENNReal.ofReal (w n u)).toReal^2) (ν n) ∧
      (∫ u,(ENNReal.ofReal (w n u)).toReal^2 ∂ν n)≤K at hn
    simpa only [hWeq] using hn
  have hW₂' : ∀ᶠ n in atTop,(∫⁻ u,(ENNReal.ofReal (w n u))^2 ∂ν n)≤ENNReal.ofReal K := by
    filter_upwards [hW₂] with n hn
    simp_rw [← ENNReal.ofReal_pow (hw₀ n _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn.2
  refine ⟨hw,⟨ENNReal.ofReal K,ENNReal.ofReal_ne_top,hW₂'⟩,?_⟩
  intro d₀ hd₀
  obtain ⟨e₁,he₁,he₁ε,hAng⟩ := exists_tendsto_integral_crossoverBulkCompact_clipped_radial_sub_orbital_anchored
    (k+1) (Nat.succ_pos _) d₀ hd₀ hδ hδ₁ hτ hq₀ q hq hRange L hL (fun n ↦ (W n:ℝ))
    hWr hWide hRat' a (.of_forall ha') ε hε ζ Z hChart hZ hWmeas ⟨K,hK₀,hW₂⟩
  refine ⟨εP₁,e₁,hεP₁,hεP₁ε₀,he₁,he₁ε,?_⟩
  intro εP hεP hεP' e he he' A₁ hA₁ u₀ O m hm hO hOB Cut E g p d S φ v γ Y x R C WU WP σ z G₀ Elim P GR Q Cut₁ S₁
  have hεPε₀ := hεP'.trans hεP₁ε₀
  let wE (n : ℕ) (x : Ω n) := ENNReal.ofReal (w n x)
  obtain ⟨hCut,_,_,_,_,_,hTest⟩ := hTests εP hεP hεPε₀ u₀
  obtain ⟨hCut₁,_,_,⟨C₀,M₀,hC₀,hM₀,hMass⟩,hI₁,hMean₁,_⟩ := hTests εP hεP hεPε₀ 1
  have hl₃ (n : ℕ) : 3≤l n+1 := by have := hSize n; dsimp [l]; omega
  obtain ⟨Rm,hRm,hRmB,hRmNear,hRmEq⟩ := exists_crossoverBulkRetainedRadialCorrection_mark
    (k:=k) l hl hl₃ a hδ hBulk d₀ hd₀ (fun n ↦ (W n:ℝ)) hWr hRat
    (fun _ _ ↦ u₀) Z b (fun n ↦ (hb n).le) hb₀ (fun _ ↦ measurable_const) hZ hCut
  have hNorm := eventually_integrable_and_integral_norm_le_of_tendsto_integral_norm_sub
    (fun n ↦ (ρ n).withDensity (d n)) (fun n ↦ (Cut₁ n).indicator (S₁ n)) (Complex.exp c)
    hM₀ (hMass.mono fun _ hn ↦ hn.2) hI₁ hMean₁
  have hExit := tendsto_measure_compl_of_retained_scalar_mean
    (fun n ↦ (ρ n).withDensity (d n)) Cut₁ hCut₁ S₁ (Complex.exp_ne_zero c)
      (hMass.mono fun _ hn ↦ hn.2.trans_lt hM₀.lt_top) hI₁ hMean₁
  refine ⟨hCut₁,hExit,⟨_,hNorm⟩,hRmEq.mono (fun n hn z₀ hz ↦ ⟨(hn z₀ hz).1,(hn z₀ hz).2.1⟩),?_⟩
  intro f hf
  have hAng₁ := hAng e he he' u₀ O m hm (fun n u ↦ hO (l n) (γ n u)) (fun n u ↦ hOB (Y n u))
  have hPos₁ := hPos εP hεP (hεP'.trans (min_le_right _ _)) A₁ hA₁
  let μ' n := (μ n).withDensity (g n)
  let ν' n := (ν n).withDensity (wE n)
  let κ' n := (κ n).withDensity (p n)
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (hWr n)
    ((hRange n).2.trans_lt (sub_lt_self _ hδ))
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : ∀ n,SFinite (ν' n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (κ' n) := fun _ ↦ Measure.withDensity.instSFinite
  have hg n : Measurable (g n) := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
  have hp n : Measurable (p n) := measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _
  have hProd n : (ρ n).withDensity (d n)=(μ' n).prod ((ν' n).prod (κ' n)) := by
    have hwp : Measurable (fun z : Ω n×(Fin (l n)→X) ↦ wE n z.1*p n z.2) :=
      ((hw n).comp measurable_fst).mul ((hp n).comp measurable_snd)
    change (ρ n).withDensity (d n)=((μ n).withDensity (g n)).prod (((ν n).withDensity (wE n)).prod (κ' n))
    rw [prod_withDensity (hw n) (hp n)]
    exact (prod_withDensity (hg n) hwp).symm
  obtain ⟨Mrad,hM,hRad⟩ := exists_eventually_lintegral_exp_crossoverBulkRadialEnergy_le
    (A:=0) (s:=1) hδ hδ₁ le_rfl zero_le_one k a a₀ ha hA (.of_forall hBulk) l r hl hr hRat'
  have hRad₁ : ∀ᶠ n in atTop,(μ' n) univ≤Mrad := by
    filter_upwards [hRad] with n hn
    rw [show (μ' n) univ=((μ n).withDensity (g n)) univ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simpa only [one_mul,zero_mul,add_zero] using hn
  let N := (ENNReal.ofReal K)^(1/2:ℝ)
  have hN : N≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hAngMass : ∀ᶠ n in atTop,(ν' n) univ≤N := by
    filter_upwards [hW₂] with n hn
    have hh := withDensity_apply_le_lintegral_sq_mul_measure_sqrt (ν n) (hw n) MeasurableSet.univ
    rw [measure_univ (μ:=ν n),ENNReal.one_rpow,mul_one] at hh
    refine hh.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
    change (∫⁻ y,(wE n y)^2 ∂ν n)≤ENNReal.ofReal K
    simp_rw [show ∀ y,(wE n y)^2=ENNReal.ofReal ((w n y)^2) from fun _ ↦
      (ENNReal.ofReal_pow (hw₀ n _) 2).symm]
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn.2
  obtain ⟨K₁,hK₁,hTmass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q
    (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hRange n).1) (fun n ↦ (hRange n).2) hq
    l W hl hW hWide hτ hRat
  let K₂ := ENNReal.ofReal (K₁+1)
  have hPosMass : ∀ᶠ n in atTop,(κ' n) univ≤K₂ := by
    have hKpos : ENNReal.ofReal K₁<K₂ :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hK₁])).mpr (lt_add_one _)
    filter_upwards [hTmass.eventually_le_const hKpos] with n hn
    let e₀ := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
    have hMap : ((ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)).restrict
        (ginibreFrameClippingBox εP)).map e₀=κ' n :=
      map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ (hRange n).1 (hRange n).2 (W n) (hW n) εP (hK n)
    rw [← hMap,Measure.map_apply e₀.measurable MeasurableSet.univ,preimage_univ]
    exact (Measure.restrict_le_self univ).trans hn
  let U₀ n (u : Ω n) := O (Y n u)
  let P₀ n (z : Fin (l n)→X) := G₀ (R n z)
  have hY n : Measurable (Y n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
    (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
  have hR n : Measurable (R n) := (measurable_crossoverClosedTangentStatePath _ _).comp (x n).measurable
  have hU₀ n : Measurable (U₀ n) := O.continuous.measurable.comp (hY n)
  have hP₀ n : Measurable (P₀ n) := G₀.continuous.measurable.comp (hR n)
  have hΓ n : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hWU n : Measurable (WU n) := by
    have hU : Measurable (fun u : Ω n ↦ fun i : J[l n] ↦ u₀*ginibreGroupIntervalProduct (γ n u) 0 i.val) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.mul ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (hΓ n))
    have hC : MeasurableSet (C n) := (measurableSet_ginibreAngularSmallStepChart e).inter
      ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
    exact (((crossoverComplexClip m hm).continuous.measurable.comp (Complex.continuous_exp.measurable.comp
      ((measurable_crossoverSchurShiftedRadialExponent _ _ _).comp hU))).indicator hC)
  have hWP n : Measurable (WP n) := (crossoverComplexClip 1 zero_lt_one).continuous.measurable.comp
    (Complex.continuous_ofReal.measurable.comp (((measurable_crossoverSourcePositiveShiftedExponent
      _ _ _ hA₁).exp).comp (x n).measurable))
  have hWU₀ n u : ‖WU n u‖≤m := by
    unfold WU
    by_cases hu : u∈C n
    · rw [indicator_of_mem hu]
      exact norm_crossoverComplexClip_le_radius hm _
    · rw [indicator_of_notMem hu,norm_zero]
      exact hm.le
  have hP₀B n z : ‖P₀ n z‖≤1 := by
    change ‖(Real.exp (-crossoverSourcePositiveContinuumCost A₁ (R n z)):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg _ _)
  let ψ : (PositivePath×CompactPath)→ᵇℂ := O.compContinuous ⟨Prod.snd,continuous_snd⟩*
    G₀.compContinuous ⟨Prod.fst,continuous_fst⟩
  let ψn n (z₀ : E n) := WU n z₀.2.1*WP n z₀.2.2
  have hψn n : Measurable (ψn n) :=
    ((hWU n).comp (measurable_fst.comp measurable_snd)).mul ((hWP n).comp (measurable_snd.comp measurable_snd))
  have hL1 := tendsto_integral_norm_crossoverProductInsertion_sub_zero μ' ν' κ' hM hN ENNReal.ofReal_ne_top
    (hRad₁.and (hAngMass.and hPosMass)) WU U₀ WP P₀ hWU hU₀ hWP hP₀ hm.le zero_le_one
    (fun n u ↦ ⟨hWU₀ n u,hOB _⟩)
    (fun n z ↦ ⟨norm_crossoverComplexClip_le_radius zero_lt_one _,hP₀B n z⟩) hAng₁ hPos₁
  have hL1' : Tendsto (fun n ↦ ∫ z₀,‖ψn n z₀-ψ (R n z₀.2.2,Y n z₀.2.1)‖ ∂(ρ n).withDensity (d n))
      atTop (𝓝 0) := hL1.congr fun n ↦ by
    rw [hProd n]
    apply integral_congr_ae
    filter_upwards [] with u
    rfl
  have hScale : Tendsto σ atTop (𝓝 0) := by
    have hLW : Tendsto (fun n ↦ (l n+1:ℝ)*(W n:ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) hWide
      exact le_mul_of_one_le_left (hWr n).le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hLW)
  let C₁ := ‖d₀‖+1
  have hC₁ : 0<C₁ := by unfold C₁; positivity
  have hδ₀ : 0<1-Real.sqrt (1-δ) := by
    have h := Real.sqrt_lt_sqrt (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
    simpa only [Real.sqrt_one,sub_pos] using h
  have haBound n : ‖a n‖≤Real.sqrt (1-δ) := Real.le_sqrt_of_sq_le (hRange n).2
  have hz : ∀ e>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤e := by
    intro e he'
    have hScale₁ : Tendsto (fun n ↦ σ n*C₁) atTop (𝓝 0) := by
      simpa only [zero_mul] using hScale.mul_const C₁
    filter_upwards [hScale₁.eventually_le_const (lt_min he' hδ₀)] with n hn i
    have hOff : ‖(σ n:ℂ)*d₀ i‖≤σ n*C₁ := by
      have hσ : 0≤σ n := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hσ]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (le_add_of_nonneg_right zero_le_one)) hσ
    refine ⟨(norm_add_le _ _).trans ?_,?_⟩
    · linarith only [haBound n,hOff,hn.trans (min_le_right _ _)]
    · change ‖a n+(σ n:ℂ)*d₀ i-a n‖≤e
      rw [add_sub_cancel_left]
      exact hOff.trans (hn.trans (min_le_left _ _))
  have hψnB (n : ℕ) (z₀ : E n) : ‖ψn n z₀‖≤m := by
    rw [show ψn n z₀=WU n z₀.2.1*WP n z₀.2.2 from rfl,norm_mul]
    exact (mul_le_mul (hWU₀ n _) (norm_crossoverComplexClip_le_radius zero_lt_one _) (norm_nonneg _) hm.le).trans_eq (mul_one _)
  let ψExact n (z₀ : E n) := Rm n z₀*ψn n z₀
  have hψExact n : Measurable (ψExact n) := (hRm n).mul (hψn n)
  have hψExactB n z₀ : ‖ψExact n z₀‖≤2*m := by
    change ‖Rm n z₀*ψn n z₀‖≤2*m
    rw [norm_mul]
    exact mul_le_mul (hRmB n z₀) (hψnB n z₀) (norm_nonneg _) (by norm_num)
  have hψ₀ n : Measurable (fun z₀ : E n ↦ ψ (R n z₀.2.2,Y n z₀.2.1)) :=
    ψ.continuous.measurable.comp (((hR n).comp (measurable_snd.comp measurable_snd)).prodMk
      ((hY n).comp (measurable_fst.comp measurable_snd)))
  have hL1Exact : Tendsto (fun n ↦ ∫ z₀,‖ψExact n z₀-ψ (R n z₀.2.2,Y n z₀.2.1)‖
      ∂(ρ n).withDensity (d n)) atTop (𝓝 0) :=
    tendsto_integral_norm_crossoverUniformInsertion_mul_sub_zero
      (fun n ↦ (ρ n).withDensity (d n)) hM₀ (hMass.mono fun _ hn ↦ hn.2)
      ψn (fun n z₀ ↦ ψ (R n z₀.2.2,Y n z₀.2.1)) Rm hψn hψ₀ hRm hm.le (norm_nonneg ψ)
      hψnB (fun _ _ ↦ ψ.norm_coe_le_norm _) hL1' hRmNear
  have h := hTest z hz (Matrix.diagonal d₀) A₁ hd₀ hA₁ ψ f hf ψExact hψExact (2*m) hψExactB hL1Exact
  refine h.congr' ?_
  filter_upwards [hRmEq] with n hn
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : u∈Cut n
  · change ((v n u.2.1*(Rm n u*(WU n u.2.1*WP n u.2.2))*φ n u.2.1)*f (P n u))*_=
      ((v n u.2.1*(Q n u*(WU n u.2.1*WP n u.2.2))*φ n u.2.1)*f (P n u))*_
    rw [(hn u hu).2.2]
  · change _*(Cut n).indicator (S n) u=_*(Cut n).indicator (S n) u
    simp only [indicator_of_notMem hu,mul_zero]

set_option maxHeartbeats 14500000 in
theorem exists_crossoverBulkHeat_clippedSchurSource_border_tests_all_anchors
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
      ∀ (A₁ : M),A₁.trace=0 → ∀ (u₀ : G) (O : CompactPath→ᵇℂ) (m : ℝ) (hm : 0<m),
      (∀ l (γ : J[l]→G),O (crossoverCompactBridgeInterpolatedPath l γ)=
        Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent u₀ (Matrix.diagonal d₀)
          (crossoverCompactBridgeInterpolatedPath l γ))) →
      (∀ y,‖O y‖≤m) →
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u₀) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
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
      let C (n : ℕ) : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
      let WU (n : ℕ) (u : Ω n) := (C n).indicator (fun y ↦
        crossoverComplexClip m hm (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u₀*ginibreGroupIntervalProduct (γ n y) 0 i.val)))) u
      let WP (n : ℕ) (z : Fin (l n)→X) := crossoverComplexClip 1 zero_lt_one
        (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A₁ (x n z)):ℂ)
      let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
      let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d₀ i
      let G₀ := crossoverSourcePositiveContinuumWeight A₁
      let Elim (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths u₀ (crossoverTensorSource (Matrix.diagonal d₀) A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout u₀ (γ n z₀.2.1)) z₀.1 (W n) (Matrix.diagonal d₀) A₁
      let GR n := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ u₀) (Z n) (a n)
      let Q (n : ℕ) (z₀ : E n) := GR n (z n) z₀/GR n (fun _ ↦ a n) z₀
      let Cut₁ n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ (1:G)) (Z n) (b n)
      let S₁ (n : ℕ) (z₀ : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z₀.2.2) (1:G) (Z n z₀.2.1) z₀.1
      (∀ n,MeasurableSet (Cut₁ n)) ∧
      Tendsto (fun n ↦ ((ρ n).withDensity (d n)) ((Cut₁ n)ᶜ)) atTop (𝓝 0) ∧
      (∃ K : ℝ,∀ᶠ n in atTop,Integrable ((Cut₁ n).indicator (S₁ n)) ((ρ n).withDensity (d n)) ∧
        (∫ z₀,‖(Cut₁ n).indicator (S₁ n) z₀‖ ∂(ρ n).withDensity (d n))≤K) ∧
      (∀ᶠ n in atTop,∀ z₀∈Cut n,IsUnit (GR n (z n) z₀) ∧ IsUnit (GR n (fun _ ↦ a n) z₀)) ∧
      ∀ (f : ℂ→ᵇℂ), UniformContinuous f →
      Tendsto (fun n ↦ ∫ z₀,
        ((v n z₀.2.1*(Q n z₀*(WU n z₀.2.1*WP n z₀.2.2))*φ n z₀.2.1)*f (P n z₀))*
          (Cut n).indicator (S n) z₀ ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            ((O y*G₀ x)*f (crossoverBlockEulerResponseDeterminant (Elim x y).1 (Elim x y).2))
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT
  obtain ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hBridge,hLoop,hw,hW₂,H⟩ :=
    exists_crossoverBulkHeat_clippedSchurSource_border_tests_all_anchors_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  exact ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hBridge,hLoop,hw,hW₂,H d₀ hd₀⟩

set_option maxHeartbeats 14500000 in
theorem exists_crossoverBulkHeat_clippedSchurSource_border_tests
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d₀ : F→ℂ) (hd₀ : (Matrix.diagonal d₀).trace=0)
    (A₁ : M) (hA₁ : A₁.trace=0) :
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
    let O := crossoverSourceCompactOrbitalWeight (Matrix.diagonal d₀)
    let m := max 1 ‖O‖
    let hm : 0<m := zero_lt_one.trans_le (le_max_left _ _)
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ) (c : ℂ)
      (A : FiniteMeasure PositivePath) (B : ProbabilityMeasure CompactPath) (cP : ℝ≥0) (cU : ℝ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ 0<cP ∧ 0<cU ∧
      A=cP • (crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)).toFiniteMeasure ∧
      CrossoverBulkCompactChartData (k+1) l q εU ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ x ∂(B:Measure CompactPath),x∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∃ εP e : ℝ,0<εP ∧ εP≤ε₀ ∧ 0<e ∧ e≤εU ∧
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ (1:G)) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let S (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (1:G) (Z n z.2.1) z.1
      let φ (n : ℕ) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase (1:G) (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let γ (n : ℕ) (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
      let Y (n : ℕ) (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n x)
      let x (n : ℕ) := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
      let R (n : ℕ) (z : Fin (l n)→X) := crossoverClosedTangentStatePath (k+1) (l n) (x n z)
      let C (n : ℕ) : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
      let WU (n : ℕ) (u : Ω n) := (C n).indicator (fun y ↦
        crossoverComplexClip m hm (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ ginibreGroupIntervalProduct (γ n y) 0 i.val)))) u
      let WP (n : ℕ) (z : Fin (l n)→X) := crossoverComplexClip 1 zero_lt_one
        (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A₁ (x n z)):ℂ)
      let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
      let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d₀ i
      let G₀ := crossoverSourcePositiveContinuumWeight A₁
      let Elim (a₁ : PositivePath) (y : CompactPath) :=
        crossoverPhysicalTensorPaths (1:G) (crossoverTensorSource (Matrix.diagonal d₀) A₁) (Real.sqrt T:ℂ)
          (crossoverPhysicalLimitGram a₁) y
      let P n (z₀ : E n) := crossoverBulkPhysicalBorderDeterminant (a n) (z n)
        (x n z₀.2.2) (ginibreClosedHeightReadout (1:G) (γ n z₀.2.1)) z₀.1 (W n) (Matrix.diagonal d₀) A₁
      let GR n := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ (1:G)) (Z n) (a n)
      let Q (n : ℕ) (z₀ : E n) := GR n (z n) z₀/GR n (fun _ ↦ a n) z₀
      (∀ᶠ n in atTop,∀ z₀∈Cut n,IsUnit (GR n (z n) z₀) ∧ IsUnit (GR n (fun _ ↦ a n) z₀)) ∧
      ∀ (f : ℂ→ᵇℂ), UniformContinuous f →
      Tendsto (fun n ↦ ∫ z₀,
        ((v n z₀.2.1*(Q n z₀*(WU n z₀.2.1*WP n z₀.2.2))*φ n z₀.2.1)*f (P n z₀))*
          (Cut n).indicator (S n) z₀ ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*
            ((O y*G₀ x)*f (crossoverBlockEulerResponseDeterminant (Elim x y).1 (Elim x y).2))
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK κ ρ c₀ T hT O m hm
  obtain ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hA,hChart,hSchedule,hB,
      _,_,εP,e,hεP,hεPε₀,he,heεU,h⟩ :=
    exists_crossoverBulkHeat_clippedSchurSource_border_tests_all_anchors (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio d₀ hd₀ hK
  have hO l' (γ : J[l']→G) : O (crossoverCompactBridgeInterpolatedPath l' γ)=
      Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent 1 (Matrix.diagonal d₀)
        (crossoverCompactBridgeInterpolatedPath l' γ)) := by
    rw [crossoverSourceCompactAnchoredOrbitalExponent_one]
    exact crossoverSourceCompactOrbitalWeight_eq_exp_of_interpolated (Matrix.diagonal d₀) l' γ
  have hOB y : ‖O y‖≤m := (O.norm_coe_le_norm _).trans (le_max_right _ _)
  refine ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hA,hChart,hSchedule,hB,
    εP,e,hεP,hεPε₀,he,heεU,?_⟩
  have h₁ := h εP hεP le_rfl e he le_rfl A₁ hA₁ 1 O m hm hO hOB
  simpa only [one_mul] using h₁.2.2.2

end NHBandPoisson
