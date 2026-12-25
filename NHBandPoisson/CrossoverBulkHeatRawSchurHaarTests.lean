module

public import NHBandPoisson.CrossoverBulkHeatClippedSchurHaarTests
public import NHBandPoisson.CrossoverBulkAngularSourceUnclipping
public import NHBandPoisson.CrossoverBulkPositiveSourceUnclipping
public import NHBandPoisson.CrossoverBulkRetainedScalarMoments
public import NHBandPoisson.CrossoverIntegratedProductError
public import NHBandPoisson.CrossoverBulkRetainedHeatCutoff
public import NHBandPoisson.CrossoverBulkRawSchurMark

/-! The retained Haar limit uses the exact shifted Schur source factors.
Square-mean clipping errors vanish against the retained signed determinant. -/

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
theorem exists_crossoverBulkHeat_rawSchurSource_haar_border_tests_common_factor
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
      (∀ n,Measurable (w n)) ∧
      (∃ mass : ℝ≥0∞,mass≠⊤ ∧ ∀ᶠ n in atTop,((ν n).withDensity (w n)) univ≤mass) ∧
      (∃ K : ℝ≥0∞,K≠⊤ ∧ ∀ᶠ n in atTop,∀ u : G,
        let C : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
        let γ (y : Ω n) := crossoverCompactDecodedChartIncrements (Z n y)
        let U := C.indicator (fun y ↦ Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ y) 0 i.val)))
        (∫⁻ y,‖U y‖ₑ^4 ∂(ν n).withDensity (w n))≤K) ∧
      (∀ n,MeasurableSet (Cut n 1)) ∧
      Tendsto (fun n ↦ (N n) ((Cut n 1)ᶜ)) atTop (𝓝 0) ∧
      (∃ R U P K : ℝ≥0∞,R≠⊤ ∧ U≠⊤ ∧ P≠⊤ ∧ K≠⊤ ∧
        let μ' n := (μ n).withDensity (g n)
        let ν' n := (ν n).withDensity (w n)
        let κ' n := (κ n).withDensity (p n)
        ∀ᶠ n in atTop,(μ' n) univ≤R ∧ (ν' n) univ≤U ∧ (κ' n) univ≤P ∧ ∀ u : G,
          (∫⁻ z,‖(Cut n u).indicator
            (fun z₀ ↦ crossoverBulkNormalizedScalarFactor (a n)
              (ginibreFrameCloseCoordinates z₀.2.2) u (Z n z₀.2.1) z₀.1) z‖ₑ^2
              ∂(μ' n).prod ((ν' n).prod (κ' n)))≤K) ∧
      (∃ K : ℝ,∀ᶠ n in atTop,∀ (A₁ : M),A₁.trace=0 → ∀ f : ℂ→ᵇℂ,
        Integrable (crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d₀ A₁ f) (H.prod (N n)) ∧
          (∫ p₀,‖crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d₀ A₁ f p₀‖ ∂H.prod (N n))≤K*‖f‖) ∧
      ∀ (A₁ : M),A₁.trace=0 →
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
      let WU (n : ℕ) (u : G) (y : Ω n) :=
        Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val))
      let WP (n : ℕ) (z : Fin (l n)→X) : ℂ :=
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
      hw,⟨Cw,hCw,hW₂⟩,H⟩ :=
    exists_crossoverBulkHeat_clippedSchurSource_haar_border_tests_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk
      r L hr hL hSize hRatio hK
  refine ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,?_⟩
  intro d₀ hd₀
  obtain ⟨εP₁,e₁,hεP₁,hεP₁ε₀,he₁,he₁εU,hTests⟩ := H d₀ hd₀
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hl₃ (n : ℕ) : 3≤l n+1 := by have := hSize n; dsimp [l]; omega
  have hWn n : 0<W n := Nat.succ_pos _
  have hW n : 0<(W n:ℝ) := by exact_mod_cast hWn n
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
  have hq₁ n : q n<1 := (hRange n).2.trans_lt (sub_lt_self _ hδ)
  have ha' n : ‖a n‖≤1 := le_of_sq_le_sq (by linarith only [hδ,hBulk n]) zero_le_one
  obtain ⟨ht,_,ht₀,_,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ l n+1) (fun n ↦ (W n:ℝ)) q hW hWide hq₀ hq hq₁ hRat'
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    have hEq : τ*(3/(2*(1-‖a₀‖^2)))=T := by
      unfold T
      field_simp [sub_ne_zero.mpr (ne_of_gt hq₀)]
    simpa only [Nat.cast_add,Nat.cast_one,hEq] using hTime
  obtain ⟨εP₂,hεP₂,Kp,hKp,hPos⟩ := exists_crossoverBulkPositiveSource_square_unclipping k a
    (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hRange n).2) hq l W hl hWn hWide hτ hRat hK
  obtain ⟨e₂,he₂,he₂εU,hAng⟩ := exists_crossoverBulkAngularSource_square_unclipping
    d₀ hd₀ hδ hδ₁ hτ hq₀ q hq hRange L hL (fun n ↦ (W n:ℝ)) hW hWide hRat'
    a (.of_forall ha') εU hεU ζ Z hChart hZ hw hCw hW₂
  let w₀ (n : ℕ) (y : Ω n) := ENNReal.ofReal
    ({x | ∀ i,ginibreAngularStepEnergy (x i)<εU}.indicator
      (fun x ↦ Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n x) (ζ ∘ x) x)) y)
  obtain ⟨εP₃,hεP₃,R₁,U₁,P₁,Ks,hR₁,hU₁,hP₁,hKs,hScalar⟩ :=
    exists_eventually_lintegral_crossoverBulkRetainedScalar_even_pow_le
      hδ hδ₁ hτ hT a a₀ ha hA hBulk l r hl hr hRat' t ht ht₀ hTime' ζ Z hZ hChart
      b (fun n ↦ (hb n).le) hb₀ 1 (by decide) hK w₀ hw hCw hW₂
  let εMax := min εP₁ (min εP₂ εP₃)
  let e := min e₁ e₂
  have hεMax : 0<εMax := lt_min hεP₁ (lt_min hεP₂ hεP₃)
  have he : 0<e := lt_min he₁ he₂
  have he' : e≤e₁ := min_le_left _ _
  obtain ⟨Ku,hKu,hUM,hUL⟩ := hAng e he (min_le_right _ _)
  refine ⟨εMax,e,hεMax,(min_le_left _ _).trans hεP₁ε₀,he,he'.trans he₁εU,?_⟩
  intro εP hεP hεPMax w E H Cut g p d N
  have hεP' : εP≤εP₁ := hεPMax.trans (min_le_left _ _)
  have hεP₂' : εP≤εP₂ := hεPMax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεP₃' : εP≤εP₃ := hεPMax.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hPositiveMoment,hPositiveError⟩ := hPos εP hεP hεP₂'
  obtain ⟨hCut,hExit,_⟩ := hTests εP hεP hεP' e he he' 0 (Matrix.trace_zero F ℂ)
  let μ' n := (μ n).withDensity (g n)
  let ν' n := (ν n).withDensity (w n)
  let κ' n := (κ n).withDensity (p n)
  let N' n := (μ' n).prod ((ν' n).prod (κ' n))
  let S₀ (n : ℕ) (p₀ : G×E n) := (Cut n p₀.1).indicator
    (fun z₀ ↦ crossoverBulkNormalizedScalarFactor (a n) (ginibreFrameCloseCoordinates z₀.2.2)
      p₀.1 (Z n z₀.2.1) z₀.1) p₀.2
  have hSc := hScalar εP hεP hεP₃'
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) (k+1)) :=
    fun _ ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hEqN₀ n : N n=N' n := by
    have hg n : Measurable (g n) := ((Complex.measurable_re.comp
      (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
    have hp n : Measurable (p n) := measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _
    have hwp : Measurable (fun z : Ω n×(Fin (l n)→X) ↦ w n z.1*p n z.2) :=
      ((hw n).comp measurable_fst).mul ((hp n).comp measurable_snd)
    change ((μ n).prod ((ν n).prod (κ n))).withDensity (d n)=
      ((μ n).withDensity (g n)).prod (((ν n).withDensity (w n)).prod ((κ n).withDensity (p n)))
    rw [prod_withDensity (hw n) (hp n)]
    exact (prod_withDensity (hg n) hwp).symm
  have hEqN : ∀ᶠ n in atTop,N n=N' n := .of_forall hEqN₀
  let : ∀ n,SFinite (μ' n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (ν' n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (κ' n) := fun _ ↦ Measure.withDensity.instSFinite
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  have hMass : ∀ᶠ n in atTop,IsFiniteMeasure (μ' n) ∧ IsFiniteMeasure (ν' n) ∧ IsFiniteMeasure (κ' n) ∧
      (μ' n).real univ≤R₁.toReal := hSc.mono fun n hn ↦
    ⟨⟨hn.1.trans_lt hR₁.lt_top⟩,⟨hn.2.1.trans_lt hU₁.lt_top⟩,⟨hn.2.2.1.trans_lt hP₁.lt_top⟩,
      ENNReal.toReal_mono hR₁ hn.1⟩
  have hS₀ n : Measurable (S₀ n) := measurable_crossoverBulkRetainedScalar_joint_anchor
    (a n) (Z n) (hZ n) (b n) (hCut n)
  have hSsq : ∀ᶠ n in atTop,∀ u : G,Integrable (fun z₀ ↦ ‖S₀ n (u,z₀)‖^2) (N' n) ∧
      (∫ z₀,‖S₀ n (u,z₀)‖^2 ∂N' n)≤Ks.toReal := by
    filter_upwards [hSc] with n hn u
    have h := hn.2.2.2 u
    change (∫⁻ z₀,ENNReal.ofReal (‖S₀ n (u,z₀)‖^(2*1)) ∂N' n)≤Ks at h
    rw [Nat.mul_one] at h
    exact integrable_and_integral_le_of_lintegral_ofReal_le
      (((hS₀ n).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2) (fun _ ↦ sq_nonneg _) hKs h
  have hUniform := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors
    (k:=k) l hl hl₃ a hδ hBulk d₀ hd₀ (fun n ↦ (W n:ℝ)) hW hRat Z b (fun n ↦ (hb n).le) hb₀ zero_lt_one
  have hInside := eventually_crossoverBulkRetained_heatSteps_lt (k:=k) l
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ) he q hRange ζ Z hChart b hb₀
  have hAE n : ∀ᵐ y ∂ν' n,(∀ i,ginibreAngularStepEnergy (y i)<εU) ∧ ginibreOrderedFinProduct y=1 := by
    apply (ae_withDensity_iff (hw n)).mpr
    filter_upwards [ae_ginibreSpectralHeatBridge_product_one (k+1) (t n) (l n)] with y hy hp
    refine ⟨?_,hy⟩
    by_contra h
    apply hp
    change ENNReal.ofReal ({x | ∀ i,ginibreAngularStepEnergy (x i)<εU}.indicator
      (fun x ↦ Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n x) (ζ ∘ x) x)) y)=0
    rw [indicator_of_notMem (show y∉{x | ∀ i,ginibreAngularStepEnergy (x i)<εU} from h),ENNReal.ofReal_zero]
  have hLift n : ∀ᵐ p₀ : G×E n ∂H.prod (N' n),
      (∀ i,ginibreAngularStepEnergy (p₀.2.2.1 i)<εU) ∧ ginibreOrderedFinProduct p₀.2.2.1=1 := by
    have hSet : MeasurableSet {y : Ω n | (∀ i,ginibreAngularStepEnergy (y i)<εU) ∧
        ginibreOrderedFinProduct y=1} := (measurableSet_ginibreAngularSmallStepChart εU).inter
      ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd
        (measurable_snd (measurable_fst hSet)))).mpr
    exact .of_forall fun _ ↦ (Measure.ae_prod_iff_ae_ae (measurable_snd (measurable_fst hSet))).mpr
        (.of_forall fun _ ↦ (Measure.ae_prod_iff_ae_ae (measurable_fst hSet)).mpr
          ((hAE n).mono fun _ h ↦ .of_forall fun _ ↦ h))
  let C₀ (n : ℕ) : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
  let γ₀ (n : ℕ) (y : Ω n) := crossoverCompactDecodedChartIncrements (Z n y)
  let angular (n : ℕ) (u : G) (y : Ω n) := (C₀ n).indicator (fun x ↦ Complex.exp
    (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
      (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ₀ n x) 0 i.val))) y
  have hC₀ n : MeasurableSet (C₀ n) := (measurableSet_ginibreAngularSmallStepChart e).inter
    ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
  have hAngM n (u : G) : Measurable (angular n u) := by
    have hγ₀ : Measurable (γ₀ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
    exact (Complex.continuous_exp.measurable.comp
      ((measurable_crossoverSchurShiftedRadialExponent_joint_anchor (γ₀ n) hγ₀ (a n) d₀ (W n)).comp
        (measurable_const.prodMk measurable_id : Measurable (fun y : Ω n ↦ (u,y))))).indicator (hC₀ n)
  let HAng := U₁.toReal+Ku.toReal
  have hHAng : 0≤HAng := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hAngSq : ∀ᶠ n in atTop,∀ u : G,Integrable (fun y ↦ ‖angular n u y‖^2) (ν' n) ∧
      (∫ y,‖angular n u y‖^2 ∂ν' n)≤HAng := by
    filter_upwards [hMass,hSc,hUM] with n hM hsc hU u
    let : IsFiniteMeasure (ν' n) := hM.2.1
    have hM' := integrable_and_integral_sq_le_of_fourth_bound (ν' n) (fun y ↦ ‖angular n u y‖)
      (fun y ↦ ‖angular n u y‖) (hAngM n u).norm (hAngM n u).norm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ le_rfl) hKu (hU u)
    exact ⟨hM'.1,hM'.2.trans (add_le_add (ENNReal.toReal_mono hU₁ hsc.2.1) le_rfl)⟩
  let hNorm := 2*Real.sqrt (R₁.toReal*(HAng*Kp.toReal))*Real.sqrt Ks.toReal
  have hνMass : ∀ᶠ n in atTop,(ν' n) univ≤U₁ := hSc.mono fun n hn ↦ hn.2.1
  have hPow (x : ℂ) : ‖x‖ₑ^4=ENNReal.ofReal (‖x‖^4) := by
    rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg x)]
  refine ⟨hw,⟨U₁,hU₁,hνMass⟩,⟨Ku,hKu,hUM.mono (fun n hn u ↦ by
    simpa only [hPow] using hn u)⟩,hCut,hExit,⟨R₁,U₁,P₁,Ks,hR₁,hU₁,hP₁,hKs,?_⟩,⟨hNorm,?_⟩,?_⟩
  · filter_upwards [hSc] with n hn
    refine ⟨hn.1,hn.2.1,hn.2.2.1,fun u ↦ ?_⟩
    simpa only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Nat.mul_one] using hn.2.2.2 u
  · filter_upwards [hUniform,hInside,hMass,hSsq,hAngSq,hPositiveMoment] with n hQ hIn hM hSq hU hPo A₁ hA₁ f
    have hQ' (u : G) (p₀ : E n) (hp : p₀∈Cut n u) :
        let σ := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
        let z (i : F) := a n+(σ:ℂ)*d₀ i
        let G₁ := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ u) (Z n) (a n)
        ‖G₁ z p₀/G₁ (fun _ ↦ a n) p₀‖≤2 := by
      intro σ z G₁
      let Q := G₁ z p₀/G₁ (fun _ ↦ a n) p₀
      have h : ‖Q-1‖<1 := (hQ u p₀ hp).2.2
      calc
        ‖Q‖=‖(Q-1)+1‖ := by rw [sub_add_cancel]
        _≤‖Q-1‖+‖(1:ℂ)‖ := norm_add_le _ _
        _≤2 := by rw [norm_one]; linarith only [h]
    let : IsFiniteMeasure (μ' n) := hM.1
    let : IsFiniteMeasure (ν' n) := hM.2.1
    let : IsFiniteMeasure (κ' n) := hM.2.2.1
    let x := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let pos (y : Fin (l n)→X) : ℂ := Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A₁ (x y))
    have hPosM : Measurable pos := Complex.continuous_ofReal.measurable.comp
      (((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hA₁).exp).comp x.measurable)
    have hPos₂ := integrable_and_integral_le_of_lintegral_ofReal_le
      (hPosM.norm.pow_const 2) (fun _ ↦ sq_nonneg _) hKp (hPo A₁ hA₁)
    have hVal := integrable_and_integral_norm_crossoverBulkRawSchurMark_le (μ' n) (ν' n) (κ' n)
      (Z n) (hZ n) (b n) (W n) (a n) (by linarith only [hBulk n,hδ]) d₀ A₁ f (C₀ n) (hC₀ n)
      (hCut n) hQ' ((hLift n).mono fun p hp hCut ↦ ⟨hIn p.1 p.2 hCut hp.1,hp.2⟩)
      ENNReal.toReal_nonneg hHAng hM.2.2.2 (fun u ↦ hSq u) (fun u ↦ hU u) hPos₂
    rw [hEqN₀ n]
    exact hVal
  intro A₁ hA₁ S φ v γ x C O m hm WU WP σ z G₀ Elim P GR Q Mark f hf I limit
  have hPos' := hPositiveError A₁ hA₁
  have hClipTests := (hTests εP hεP hεP' e he he' A₁ hA₁).2.2
  let U (n : ℕ) (z₀ : G×Ω n) := (C n).indicator (WU n z₀.1) z₀.2
  let Uc (n : ℕ) (z₀ : G×Ω n) := crossoverComplexClip m hm (U n z₀)
  let Pc n := crossoverComplexClip 1 zero_lt_one ∘ WP n
  let J (n : ℕ) (p₀ : G×E n) := v n p₀.2.2.1*Q n p₀.1 p₀.2*φ n p₀.1 p₀.2.2.1*f (P n p₀.1 p₀.2)
  let eu (n : ℕ) (z₀ : G×Ω n) := ‖U n z₀-Uc n z₀‖
  let ep n (z₀ : Fin (l n)→X) := ‖WP n z₀-Pc n z₀‖
  let J₁ (n : ℕ) (p₀ : G×E n) :=
    J n p₀*((U n (p₀.1,p₀.2.2.1)-Uc n (p₀.1,p₀.2.2.1))*WP n p₀.2.2.2)*S₀ n p₀
  let J₂ (n : ℕ) (p₀ : G×E n) :=
    J n p₀*(Uc n (p₀.1,p₀.2.2.1)*(WP n p₀.2.2.2-Pc n p₀.2.2.2))*S₀ n p₀
  let Ic (n : ℕ) (p₀ : G×E n) := J n p₀*(Uc n (p₀.1,p₀.2.2.1)*Pc n p₀.2.2.2)*S₀ n p₀
  have hγ n : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hC n : MeasurableSet (C n) := (measurableSet_ginibreAngularSmallStepChart e).inter
    ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
  have hU n : Measurable (U n) := (Complex.continuous_exp.measurable.comp
    (measurable_crossoverSchurShiftedRadialExponent_joint_anchor (γ n) (hγ n) (a n) d₀ (W n))).indicator
      (measurable_snd (hC n))
  have hUc n : Measurable (Uc n) := (crossoverComplexClip m hm).continuous.measurable.comp (hU n)
  have hPsrc n : Measurable (WP n) := Complex.continuous_ofReal.measurable.comp
    (((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hA₁).exp).comp (x n).measurable)
  have hPc n : Measurable (Pc n) := (crossoverComplexClip 1 zero_lt_one).continuous.measurable.comp (hPsrc n)
  have heu n : Measurable (eu n) := ((hU n).sub (hUc n)).norm
  have hep n : Measurable (ep n) := ((hPsrc n).sub (hPc n)).norm
  have hJ n : Measurable (J n) := by
    have hπ : Measurable (fun z₀ : G×E n ↦ z₀.2.2.1) := measurable_fst.comp
      (measurable_snd.comp measurable_snd)
    have hv : Measurable (v n) := (measurable_compactPhaseCharacter 1).comp
      (Complex.measurable_im.comp ((measurable_ginibreCyclicOrdinaryAngularAction _ _ _).comp
        (measurable_crossoverCenterAngularChartMatrix (hZ n))))
    have hφ : Measurable (fun z₀ : G×E n ↦ φ n z₀.1 z₀.2.2.1) := Complex.continuous_exp.measurable.comp
      (measurable_crossoverBulkScalarAngularPhase_comp (k:=k) (l:=l n) measurable_fst ((hZ n).comp hπ))
    have hQ : Measurable (fun z₀ : G×E n ↦ Q n z₀.1 z₀.2) :=
      (measurable_crossoverBulkPhysicalShiftedRadialDeterminant_joint_anchor (Z n) (hZ n) (a n) (z n)).div
        (measurable_crossoverBulkPhysicalShiftedRadialDeterminant_joint_anchor (Z n) (hZ n) (a n) (fun _ ↦ a n))
    have hP : Measurable (fun z₀ : G×E n ↦ P n z₀.1 z₀.2) :=
      measurable_crossoverBulkPhysicalBorderDeterminant_joint_anchor (Z n) (hZ n) (W n) (a n)
        (by linarith only [hBulk n,hδ]) (z n) (Matrix.diagonal d₀) A₁
    exact (((hv.comp hπ).mul hQ).mul hφ).mul (f.continuous.measurable.comp hP)
  have hπU n : Measurable (fun x : G×E n ↦ (x.1,x.2.2.1)) := measurable_fst.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hπP n : Measurable (fun x : G×E n ↦ x.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hJ₁ n : Measurable (J₁ n) := ((hJ n).mul (((hU n).sub (hUc n)).comp (hπU n) |>.mul
    ((hPsrc n).comp (hπP n)))).mul (hS₀ n)
  have hJ₂ n : Measurable (J₂ n) := ((hJ n).mul (((hUc n).comp (hπU n)).mul
    (((hPsrc n).sub (hPc n)).comp (hπP n)))).mul (hS₀ n)
  let D := 2*‖f‖
  have hD : 0≤D := by unfold D; positivity
  have hJBound : ∀ᶠ n in atTop,∀ (u : G) (y : E n),y∈Cut n u → ‖J n (u,y)‖≤D := by
    filter_upwards [hUniform] with n hn u y hy
    have h := (hn u y hy).2.2
    change ‖Q n u y-1‖<1 at h
    have hQ : ‖Q n u y‖≤2 := calc
      ‖Q n u y‖=‖(Q n u y-1)+1‖ := by rw [sub_add_cancel]
      _≤‖Q n u y-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _≤2 := by rw [norm_one]; linarith only [h]
    unfold J D
    simp only [norm_mul,show ‖v n y.2.1‖=1 from norm_compactPhaseCharacter _ _,
      show ‖φ n u y.2.1‖=1 from norm_exp_crossoverBulkScalarAngularPhase _ _,one_mul,mul_one]
    exact mul_le_mul hQ (f.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
  have hPt₁ : ∀ᶠ n in atTop,∀ u y,‖J₁ n (u,y)‖≤D*(eu n (u,y.2.1)*‖WP n y.2.2‖*‖S₀ n (u,y)‖) := by
    filter_upwards [hJBound] with n hn u y
    by_cases hy : y∈Cut n u
    · simp only [J₁,eu,norm_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hn u y hy) (by positivity)
    · simp only [J₁,S₀,indicator_of_notMem hy,mul_zero,norm_zero,le_rfl]
  have hPt₂ : ∀ᶠ n in atTop,∀ u y,‖J₂ n (u,y)‖≤D*(‖Uc n (u,y.2.1)‖*ep n y.2.2*‖S₀ n (u,y)‖) := by
    filter_upwards [hJBound] with n hn u y
    by_cases hy : y∈Cut n u
    · simp only [J₂,ep,norm_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hn u y hy) (by positivity)
    · simp only [J₂,S₀,indicator_of_notMem hy,mul_zero,norm_zero,le_rfl]
  let Ku' := U₁.toReal+Ku.toReal
  have hKu' : 0≤Ku' := by unfold Ku'; positivity
  have hU₂ : ∀ᶠ n in atTop,∀ u : G,
      (Integrable (fun y ↦ (eu n (u,y))^2) (ν' n) ∧ (∫ y,(eu n (u,y))^2 ∂ν' n)≤Ku') ∧
      (Integrable (fun y ↦ ‖Uc n (u,y)‖^2) (ν' n) ∧ (∫ y,‖Uc n (u,y)‖^2 ∂ν' n)≤Ku') := by
    filter_upwards [hMass,hSc,hUM] with n hn hsc hu u
    let : IsFiniteMeasure (ν' n) := hn.2.1
    have hνBound : (ν' n).real univ+Ku.toReal≤Ku' :=
      add_le_add (ENNReal.toReal_mono hU₁ hsc.2.1) le_rfl
    have hMeas : Measurable (fun y ↦ ‖U n (u,y)‖) :=
      ((hU n).comp (measurable_const.prodMk measurable_id)).norm
    have hM : (∫⁻ y,ENNReal.ofReal (‖U n (u,y)‖^4) ∂ν' n)≤Ku := hu u
    obtain ⟨hi₁,hb₁⟩ := integrable_and_integral_sq_le_of_fourth_bound (ν' n)
      (fun y ↦ eu n (u,y)) (fun y ↦ ‖U n (u,y)‖) ((heu n).comp (measurable_const.prodMk measurable_id))
      hMeas (fun _ ↦ norm_nonneg _) (fun y ↦ by
        simpa only [sub_zero] using
          (norm_sub_crossoverComplexClip_le_of_norm_le (f:=U n (u,y)) (g:=0) (r:=m) hm
            (by rw [norm_zero]; exact hm.le))) hKu hM
    obtain ⟨hi₂,hb₂⟩ := integrable_and_integral_sq_le_of_fourth_bound (ν' n)
      (fun y ↦ ‖Uc n (u,y)‖) (fun y ↦ ‖U n (u,y)‖) ((hUc n).comp (measurable_const.prodMk measurable_id)).norm
      hMeas (fun _ ↦ norm_nonneg _) (fun y ↦ norm_crossoverComplexClip_le hm _) hKu hM
    exact ⟨⟨hi₁,hb₁.trans hνBound⟩,⟨hi₂,hb₂.trans hνBound⟩⟩
  have hP₂ : ∀ᶠ n in atTop,Integrable (fun z₀ ↦ ‖WP n z₀‖^2) (κ' n) ∧
      (∫ z₀,‖WP n z₀‖^2 ∂κ' n)≤Kp.toReal := hPositiveMoment.mono fun n hn ↦
    integrable_and_integral_le_of_lintegral_ofReal_le
      ((hPsrc n).norm.pow_const 2) (fun _ ↦ sq_nonneg _) hKp (hn A₁ hA₁)
  have hPe : ∀ᶠ n in atTop,Integrable (fun z₀ ↦ (ep n z₀)^2) (κ' n) ∧
      (∫ z₀,(ep n z₀)^2 ∂κ' n)≤1 := (hPos'.1.and (hPos'.2.eventually_le_const zero_lt_one)).mono
    fun _ h ↦ ⟨h.1,h.2⟩
  have hPZero : Tendsto (fun n ↦ ∫ z₀,(ep n z₀)^2 ∂κ' n) atTop (𝓝 0) := hPos'.2
  have hUZero (u : G) : Tendsto (fun n ↦ ∫ y,(eu n (u,y))^2 ∂ν' n) atTop (𝓝 0) := (hUL u).2
  have hLim₁ (u : G) : Tendsto (fun n ↦ (∫ y,(eu n (u,y))^2 ∂ν' n)*
      (∫ z₀,‖WP n z₀‖^2 ∂κ' n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)) ?_ (by simpa only [zero_mul] using (hUZero u).mul_const Kp.toReal)
    exact hP₂.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn.2 (integral_nonneg fun _ ↦ sq_nonneg _)
  have hLim₂ (u : G) : Tendsto (fun n ↦ (∫ y,‖Uc n (u,y)‖^2 ∂ν' n)*
      (∫ z₀,(ep n z₀)^2 ∂κ' n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)) ?_ (by simpa only [mul_zero] using hPZero.const_mul Ku')
    exact hU₂.mono fun n hn ↦ mul_le_mul_of_nonneg_right (hn u).2.2 (integral_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨hInt₁,hJLim₁⟩ := eventually_integrable_and_tendsto_integral_of_product_square_error H μ' ν' κ'
    J₁ S₀ hJ₁ hS₀ eu (fun n z₀ ↦ ‖WP n z₀‖) heu (fun n ↦ (hPsrc n).norm)
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) hD hPt₁ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hKu' ENNReal.toReal_nonneg hMass hSsq ((hU₂.mono fun n hn u ↦ (hn u).1).and hP₂) hLim₁
  obtain ⟨hInt₂,hJLim₂⟩ := eventually_integrable_and_tendsto_integral_of_product_square_error H μ' ν' κ'
    J₂ S₀ hJ₂ hS₀ (fun n y ↦ ‖Uc n y‖) ep (fun n ↦ (hUc n).norm) hep
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) hD hPt₂ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hKu' zero_le_one hMass hSsq ((hU₂.mono fun n hn u ↦ (hn u).2).and hPe) hLim₂
  have hClipEq n (u : G) (y : Ω n) : Uc n (u,y)=
      (C n).indicator (fun y' ↦ crossoverComplexClip m hm (WU n u y')) y := by
    unfold Uc U
    by_cases h : y∈C n
    · simp only [indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h,crossoverComplexClip_eq_self_of_norm_le hm (by simpa using hm.le)]
  obtain ⟨hIc,hLc⟩ := hClipTests f hf
  have hIcEq n (p₀ : G×E n) : Ic n p₀=
      ((v n p₀.2.2.1*(Q n p₀.1 p₀.2*
        ((C n).indicator (fun y ↦ crossoverComplexClip m hm (WU n p₀.1 y)) p₀.2.2.1*
          crossoverComplexClip 1 zero_lt_one (WP n p₀.2.2.2)))*φ n p₀.1 p₀.2.2.1)*f (P n p₀.1 p₀.2))*
          (Cut n p₀.1).indicator (S n p₀.1) p₀.2 := by
    rw [show Ic n p₀=J n p₀*(Uc n (p₀.1,p₀.2.2.1)*Pc n p₀.2.2.2)*S₀ n p₀ from rfl,hClipEq]
    simp only [J,Pc,S₀,Function.comp_apply]
    ring
  have hCL : Tendsto (fun n ↦ ∫ p₀,Ic n p₀ ∂H.prod (N' n)) atTop (𝓝 (∫ u,limit u ∂H)) := by
    refine hLc.congr' ?_
    filter_upwards [hEqN] with n hn
    change _=(∫ p₀,Ic n p₀ ∂H.prod (N' n))
    rw [← hn]
    exact integral_congr_ae (.of_forall fun p₀ ↦ (hIcEq n p₀).symm)
  have hCI : ∀ᶠ n in atTop,Integrable (Ic n) (H.prod (N' n)) := by
    filter_upwards [hIc,hEqN] with n hi hn
    rw [← hn]
    exact hi.congr (.of_forall fun p₀ ↦ (hIcEq n p₀).symm)
  let F₀ n := Ic n+J₁ n+J₂ n
  have hF₀I : ∀ᶠ n in atTop,Integrable (F₀ n) (H.prod (N' n)) :=
    (hCI.and (hInt₁.and hInt₂)).mono fun _ h ↦ (h.1.add h.2.1).add h.2.2
  have hF₀L : Tendsto (fun n ↦ ∫ p₀,F₀ n p₀ ∂H.prod (N' n)) atTop (𝓝 (∫ u,limit u ∂H)) := by
    have h := (hCL.add hJLim₁).add hJLim₂
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hCI,hInt₁,hInt₂] with n hc h₁ h₂
    symm
    calc
      (∫ p₀,F₀ n p₀ ∂H.prod (N' n)) =
          (∫ p₀,(Ic n+J₁ n) p₀ ∂H.prod (N' n))+(∫ p₀,J₂ n p₀ ∂H.prod (N' n)) :=
        integral_add (hc.add h₁) h₂
      _ = _ := congrArg (fun z : ℂ ↦ z+(∫ p₀,J₂ n p₀ ∂H.prod (N' n))) (integral_add hc h₁)
  have hExt : ∀ᶠ n in atTop,F₀ n=ᵐ[H.prod (N' n)] I n := by
    filter_upwards [hInside] with n hn
    filter_upwards [hLift n] with p₀ hp
    by_cases hz : p₀.2∈Cut n p₀.1
    · have he' : p₀.2.2.1∈C n := ⟨hn p₀.1 p₀.2 hz hp.1,hp.2⟩
      simp only [F₀,I,Mark,Ic,J₁,J₂,Pi.add_apply,J,S₀,U,indicator_of_mem he']
      ring
    · simp only [F₀,I,Ic,J₁,J₂,Pi.add_apply,S₀,indicator_of_notMem hz,mul_zero,add_zero]
  refine ⟨?_,?_⟩
  · filter_upwards [hF₀I,hExt,hEqN] with n hi he hn
    rw [hn]
    exact hi.congr he
  · refine hF₀L.congr' ?_
    filter_upwards [hExt,hEqN] with n he hn
    rw [hn]
    exact integral_congr_ae he

set_option maxHeartbeats 12000000 in
theorem exists_crossoverBulkHeat_rawSchurSource_haar_border_tests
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
      (∀ n,Measurable (w n)) ∧
      (∃ mass : ℝ≥0∞,mass≠⊤ ∧ ∀ᶠ n in atTop,((ν n).withDensity (w n)) univ≤mass) ∧
      (∃ K : ℝ≥0∞,K≠⊤ ∧ ∀ᶠ n in atTop,∀ u : G,
        let C : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
        let γ (y : Ω n) := crossoverCompactDecodedChartIncrements (Z n y)
        let U := C.indicator (fun y ↦ Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ y) 0 i.val)))
        (∫⁻ y,‖U y‖ₑ^4 ∂(ν n).withDensity (w n))≤K) ∧
      (∀ n,MeasurableSet (Cut n 1)) ∧
      Tendsto (fun n ↦ (N n) ((Cut n 1)ᶜ)) atTop (𝓝 0) ∧
      (∃ K : ℝ,∀ᶠ n in atTop,∀ (A₁ : M),A₁.trace=0 → ∀ f : ℂ→ᵇℂ,
        Integrable (crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d₀ A₁ f) (H.prod (N n)) ∧
          (∫ p₀,‖crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d₀ A₁ f p₀‖ ∂H.prod (N n))≤K*‖f‖) ∧
      ∀ (A₁ : M),A₁.trace=0 →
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
      let WU (n : ℕ) (u : G) (y : Ω n) :=
        Complex.exp (crossoverSchurShiftedRadialExponent (a n) d₀ (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val))
      let WP (n : ℕ) (z : Fin (l n)→X) : ℂ :=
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
  obtain ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,Hme⟩ := exists_crossoverBulkHeat_rawSchurSource_haar_border_tests_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRatio hK
  refine ⟨εU,ε₀,ζ,Z,b,c,A,B,cP,cU,hεU,hε₀,hζ,hZ,hb,hb₀,hcP,hcU,hAeq,hChart,hSchedule,hLoop,?_⟩
  obtain ⟨εMax,e,hεMax,hεMax',he,heU,hMe⟩ := Hme d₀ hd₀
  refine ⟨εMax,e,hεMax,hεMax',he,heU,?_⟩
  intro εP hεP hεP'
  obtain ⟨hw,hM,hU,hCut,hExit,_,hDom,hTests⟩ := hMe εP hεP hεP'
  exact ⟨hw,hM,hU,hCut,hExit,hDom,hTests⟩

end NHBandPoisson
