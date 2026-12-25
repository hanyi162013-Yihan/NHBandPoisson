module

public import NHBandPoisson.CrossoverBulkHeatScalarPhaseTests
public import NHBandPoisson.CrossoverBulkCompactReferencePathTests
public import NHBandPoisson.CrossoverBulkPositiveReferencePathTests
public import NHBandPoisson.CrossoverWeightedFiniteMovingPathTests
public import NHBandPoisson.CrossoverBulkPositiveEndpointReference

/-! Bounded joint tests of the closed positive path and compact loop
converge with the exact angular winding and the radial Gaussian mass. -/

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

set_option maxHeartbeats 16000000 in
theorem exists_crossoverBulkHeatScalarFactor_moving_joint_path_tests
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef)
      (anchor : ∀ n,Ω n→G), (∀ n,Measurable (anchor n)) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    let T : ℝ := τ/(2*(1-‖a₀‖^2)/3)
    let hT : 0<T := div_pos hτ (by linarith only [hA,hδ])
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ) (c : ℂ)
      (A Aref : FiniteMeasure PositivePath) (B : ProbabilityMeasure CompactPath)
      (cP : ℝ≥0) (cU : ℝ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ A≠0 ∧ 0<cP ∧ 0<cU ∧ A=cP • Aref ∧
      (∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n:ℝ) univ<⊤,
        Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n:ℝ) (hFin n))
          atTop (𝓝 Aref)) ∧
      Aref=(crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k
        (crossoverCholeskyEndpointZero k)).toFiniteMeasure ∧
      CrossoverBulkCompactChartData (k+1) l q εU ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ x ∂(B:Measure CompactPath),x∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ εP,0<εP → εP≤ε₀ →
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
      let u (n : ℕ) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase (anchor n x) (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let Y (n : ℕ) (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (Z n x))
      let R (n : ℕ) (x : Fin (l n)→X) := crossoverClosedTangentStatePath (k+1) (l n)
        ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm x)
      (∀ n,Measurable (w n)) ∧
      (∃ D≥(0:ℝ),∀ᶠ n in atTop,Integrable (fun x ↦ ((w n x).toReal)^2) (ν n) ∧
        (∫ x,((w n x).toReal)^2 ∂ν n)≤D) ∧
      (∀ n,MeasurableSet (Cut n)) ∧
      (∃ C R₀ : ℝ≥0∞, C≠⊤ ∧ R₀≠⊤ ∧ ∀ᶠ n in atTop,
        ((μ n).withDensity (g n)) univ*((ν n).withDensity (w n)) univ≤C ∧
        ((ρ n).withDensity (d n)) univ≤R₀) ∧
      (∀ᶠ n in atTop,((ρ n).withDensity (d n)) univ≠⊤ ∧
        Integrable (fun z ↦ (Cut n).indicator (f n) z-Complex.exp c) ((ρ n).withDensity (d n))) ∧
      Tendsto (fun n ↦ ∫ z,‖(Cut n).indicator (f n) z-Complex.exp c‖ ∂(ρ n).withDensity (d n))
        atTop (𝓝 0) ∧
      ∀ (ψ : (PositivePath×CompactPath)→ᵇℂ)
        (ψn : ℕ→PositivePath×CompactPath→ℂ), (∀ n,Measurable (ψn n)) →
        ∀ P : ℝ,0≤P → (∀ n z,‖ψn n z‖≤P) →
        (∀ K : Set (PositivePath×CompactPath),IsCompact K → ∀ e>0,
          ∀ᶠ n in atTop,∀ z∈K,‖ψn n z-ψ z‖≤e) →
      Tendsto (fun n ↦ ∫ z,(v n z.2.1*ψn n (R n z.2.2,Y n z.2.1))*u n z.2.1*
        (Cut n).indicator (f n) z ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*ψ (x,y)
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK anchor hAnchor κ ρ c₀ T hT
  obtain ⟨ε,ε₀,ζ,Z,b,c,hε,hε₀,hζ,hZ,hChart,hb,hb₀,hSigned⟩ :=
    exists_crossoverBulkHeatScalarFactor_phase_tests (k:=k) hδ hδ₁ hτ a a₀ ha hA
      hBulk r L hr hL hRatio hK anchor hAnchor
  let q₀ := ‖a₀‖^2
  let qMax := 1-δ
  let S := (2*(1-q₀)/3)⁻¹
  have hq₀ : q₀∈Icc (0:ℝ) qMax := ⟨sq_nonneg _,by unfold q₀ qMax; linarith only [hA]⟩
  have hqr (n : ℕ) : q n∈Icc (0:ℝ) qMax := ⟨sq_nonneg _,by unfold q qMax; linarith only [hBulk n]⟩
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hq₁ n : q n<1 := by unfold q; linarith only [hBulk n,hδ]
  have hq₀₁ : q₀<1 := by unfold q₀; linarith only [hA,hδ]
  have hRatio' : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio'
  have hW n : 0<W n := Nat.succ_pos _
  have hWr n : 0<(W n:ℝ) := by exact_mod_cast hW n
  have hWide : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  have hWideR : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hWide
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  obtain ⟨ht,_,ht₀,_,_⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ 1+L n+1) (fun n ↦ (W n:ℝ)) q hWr hWideR hq₀₁ hq hq₁ hRatio'
  have hScale (n : ℕ) : (W n:ℝ)*(2*(1-q n)/3)*t n=1 := by
    change (W n:ℝ)*(2*(1-q n)/3)*crossoverBulkCompactHeatStep (W n) (q n)=1
    unfold crossoverBulkCompactHeatStep
    field_simp [(hWr n).ne',(sub_pos.mpr (hq₁ n)).ne']
  let Y (n : ℕ) (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
    (crossoverCompactDecodedChartIncrements (Z n x))
  let R (n : ℕ) (x : Fin (l n)→X) := crossoverClosedTangentStatePath (k+1) (l n)
    ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm x)
  let U n (x : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n x) (ζ ∘ x) x
  let w n (x : Ω n) := ({y | ∀ i,ginibreAngularStepEnergy (y i)<ε}.indicator (Real.exp ∘ U n)) x
  have hw₀ n (x : Ω n) : 0≤w n x := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
  obtain ⟨hw,hW₂,_,_,_,_,_⟩ := hSigned ε₀ hε₀ le_rfl
  have hWeq n (x : Ω n) : (ENNReal.ofReal (w n x)).toReal=w n x := ENNReal.toReal_ofReal (hw₀ n x)
  have hw' n : Measurable (w n) := by
    have h := (hw n).ennreal_toReal
    change Measurable (fun x ↦ (ENNReal.ofReal (w n x)).toReal) at h
    simpa only [hWeq] using h
  obtain ⟨D,hD,hW₂'⟩ := hW₂
  have hWₘ : ∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧ (∫ x,(w n x)^2 ∂ν n)≤D := by
    filter_upwards [hW₂'] with n hn
    have hEq : (fun x : Ω n ↦ (ENNReal.ofReal (w n x)).toReal^2)=(fun x ↦ (w n x)^2) :=
      funext fun x ↦ congrArg (fun u : ℝ ↦ u^2) (hWeq n x)
    exact hEq ▸ hn
  obtain ⟨σ,B,hB,hLoop,hTight,hCompact⟩ :=
    exists_tendsto_crossoverBulkCompactReferencePathTests_with_tightness (k+1) (Nat.succ_pos _)
      (show 0≤qMax by unfold qMax; linarith) (show qMax<1 by unfold qMax; linarith)
      hq₀ hτ q hq hqr L hL t (fun n ↦ (W n:ℝ)) ht ht₀ hWr hScale hRatio'
      hε ζ Z hChart hZ hw' hD hWₘ
  obtain ⟨A,σP,hANe,hReference,hPositive⟩ :=
    exists_tendsto_crossoverBulkPositiveClippedReferencePathTests_with_reference
    k q hδ hδ₁ hτ hq₀.1 (fun n ↦ (hqr n).1) (fun n ↦ (hqr n).2)
    hq l W hl hW hWideR hRat hK
  let cP := Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σP:ℝ)/2))
  let cU := Real.exp (crossoverCompactLogAmplitudeLimit (k+1) T S q₀-τ*(σ:ℝ)/2)
  let sP : ℝ≥0 := ⟨cP,Real.exp_nonneg _⟩
  let A' : FiniteMeasure PositivePath := sP • A
  have hA' : A'≠0 := by
    intro h
    have hMass := congrArg FiniteMeasure.mass h
    change A' univ=0 at hMass
    rw [show A' univ=sP*(A univ) from FiniteMeasure.smul_apply _ _ _] at hMass
    have hsP : sP ≠ 0 := by
      intro h
      have h' : cP = 0 := congrArg (fun u : ℝ≥0 ↦ (u:ℝ)) h
      exact (Real.exp_pos _).ne' h'
    exact (mul_ne_zero hsP ((FiniteMeasure.mass_nonzero_iff A).mpr hANe)) hMass
  have hsP : 0<sP := Real.exp_pos _
  have hTime : 3*τ/(2*(1-q₀))=T := by
    change 3*τ/(2*(1-q₀))=τ/(2*(1-q₀)/3)
    field_simp [(sub_pos.mpr hq₀₁).ne']
  have hAref := crossoverBulkPositiveReference_eq_endpointBridge k q hδ hδ₁
    (fun n ↦ (hqr n).1) (fun n ↦ (hqr n).2) hq l hl (fun n ↦ (W n:ℝ)) hWr hτ hRat hT hTime A hReference
  refine ⟨ε,ε₀,ζ,Z,b,c,A',A,B,sP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hA',hsP,Real.exp_pos _,rfl,
    hReference,hAref,hChart,hB,hLoop,?_⟩
  intro εP hεP hCut Cut E g wE p d f u v Y' R'
  obtain ⟨hwPhase,hSqPhase,hChartMeas,hMass,hIntegrable,hMean,hPhase⟩ := hSigned εP hεP hCut
  refine ⟨hwPhase,hSqPhase,hChartMeas,hMass,hIntegrable,hMean,?_⟩
  intro ψ ψn hψn P hP hBound hNear
  let σPₙ n := (κ n).withDensity (p n)
  let σUₙ n := (ν n).withDensity (wE n)
  let vTest (n : ℕ) (z : Ω n×(Fin (l n)→X)) := v n z.1*ψn n (R n z.2,Y n z.1)
  have hY n : Measurable (Y n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
    (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
  have hR n : Measurable (R n) := (measurable_crossoverClosedTangentStatePath _ _).comp
    (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm.measurable
  have hv n : Measurable (v n) := (measurable_compactPhaseCharacter 1).comp
    (Complex.measurable_im.comp ((measurable_ginibreCyclicOrdinaryAngularAction _ _ _).comp
      (measurable_crossoverCenterAngularChartMatrix (hZ n))))
  have hTestMeas n : Measurable (vTest n) :=
    ((hv n).comp measurable_fst).mul ((hψn n).comp
      (((hR n).comp measurable_snd).prodMk ((hY n).comp measurable_fst)))
  have hTestBound n z : ‖vTest n z‖≤P := by
    unfold vTest v
    rw [norm_mul,norm_compactPhaseCharacter,one_mul]
    exact hBound n _
  let F₀ := ∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*ψ (x,y)
    ∂(B:Measure CompactPath)) ∂(A':Measure PositivePath)
  refine hPhase vTest hTestMeas P hTestBound F₀ ?_
  let vU (n : ℕ) (x : Ω n) := (w n x:ℂ)*v n x*u n x
  let v₀ (y : CompactPath) := (cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y
  have hu n : Measurable (u n) := Complex.continuous_exp.measurable.comp
    (measurable_crossoverBulkScalarAngularPhase_comp (k:=k) (l:=l n) (hAnchor n) (hZ n))
  have hVU n : Measurable (vU n) :=
    ((Complex.continuous_ofReal.measurable.comp (hw' n)).mul (hv n)).mul (hu n)
  have hV₀ : Measurable v₀ := measurable_const.mul
    (crossoverSourceCompactWindingSignTest (k+1) (k+1)).continuous.measurable
  have hI₀ : Integrable v₀ (B:Measure CompactPath) :=
    ((crossoverSourceCompactWindingSignTest (k+1) (k+1)).integrable _).const_mul _
  have hNorm n x : ‖vU n x‖=w n x := by
    unfold vU u v
    rw [norm_mul,norm_mul,norm_compactPhaseCharacter,norm_exp_crossoverBulkScalarAngularPhase,mul_one,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (hw₀ n x)]
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  have hIntU : ∀ᶠ n in atTop,Integrable (vU n) (ν n) ∧ (∫ x,‖vU n x‖ ∂ν n)≤D+1 := by
    filter_upwards [hWₘ] with n hn
    have hBound (x : Ω n) : ‖vU n x‖≤(w n x)^2+1 := by
      rw [hNorm]
      nlinarith only [sq_nonneg (w n x-1/2)]
    have hI := hn.1.add (integrable_const (1:ℝ))
    have hV : Integrable (vU n) (ν n) := hI.mono' (hVU n).aestronglyMeasurable (.of_forall hBound)
    refine ⟨hV,(integral_mono hV.norm hI hBound).trans ?_⟩
    have hEq := integral_add hn.1 (integrable_const (1:ℝ))
    simp only [integral_const,probReal_univ,one_smul] at hEq
    change (∫ x,(w n x)^2+1 ∂ν n)≤D+1
    rw [hEq]
    exact add_le_add_left hn.2 1
  have hTight' : ∀ e>0,∃ K : Set CompactPath,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ x in (Y n) ⁻¹' Kᶜ,‖vU n x‖ ∂ν n)≤e := by
    intro e he
    obtain ⟨K,hK,hK'⟩ := hTight e he
    exact ⟨K,hK,hK'.mono fun n hn ↦ by simpa only [hNorm] using hn⟩
  have haDisk : ∀ᶠ n in atTop,‖a n‖<1 := .of_forall fun n ↦
    (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hq₁ n)
  have hWeak (F₀' : CompactPath→ᵇℂ) :
      Tendsto (fun n ↦ ∫ y,vU n y*F₀' (Y n y) ∂ν n) atTop (𝓝 (∫ y,v₀ y*F₀' y ∂(B:Measure CompactPath))) := by
    have h := hCompact a haDisk F₀'
    rw [← integral_const_mul] at h
    have hlim : (∫ y,(cU:ℂ)*(F₀' y*crossoverSourceCompactWindingSignTest (k+1) (k+1) y) ∂(B:Measure CompactPath))=
        ∫ y,v₀ y*F₀' y ∂(B:Measure CompactPath) := by
      apply integral_congr_ae
      exact .of_forall fun y ↦ by unfold v₀; ring
    rw [hlim] at h
    refine h.congr fun n ↦ integral_congr_ae (.of_forall fun y ↦ ?_)
    have hPhase := exp_crossoverBulkScalarAngularPhase_eq_flatPhase (a n)
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ (hBulk n)).1
      (anchor n y) (Z n y)
    change (w n y:ℂ)*v n y*F₀' (Y n y)*crossoverSourceCompactFlatPhase (a n) (Z n y)=vU n y*F₀' (Y n y)
    unfold vU u
    rw [hPhase]
    ring
  obtain ⟨m,_,hMassPos⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀.1 hδ hδ₁
    (fun n ↦ (hqr n).1) (fun n ↦ (hqr n).2) hq l W hl hW hWideR hτ hRat
  have hFinPos : ∀ᶠ n in atTop,σPₙ n univ<⊤ := by
    filter_upwards [hMassPos.eventually_lt_const ENNReal.ofReal_lt_top] with n hn
    rw [show σPₙ n=(Measure.restrict (ginibreFrameTrueTangentMeasure k (l n) (W n) (q n))
      (ginibreFrameClippingBox εP)).map (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)) from
      (map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ (hqr n).1 (hqr n).2 (W n) (hW n) εP (hK n)).symm,
      Measure.map_apply (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).measurable MeasurableSet.univ,
      preimage_univ]
    exact (Measure.restrict_le_self univ).trans_lt hn
  have hPos (g₀ : PositivePath→ᵇℂ) : Tendsto (fun n ↦ ∫ x,g₀ (R n x) ∂σPₙ n) atTop
      (𝓝 (∫ x,g₀ x ∂(A':Measure PositivePath))) := by
    have h := hPositive εP hεP g₀
    change Tendsto _ atTop (𝓝 ((cP:ℂ)*(∫ x,g₀ x ∂(A:Measure PositivePath)))) at h
    have hEq : (∫ x,g₀ x ∂(A':Measure PositivePath))=(cP:ℂ)*(∫ x,g₀ x ∂(A:Measure PositivePath)) := by
      rw [FiniteMeasure.toMeasure_smul]
      change (∫ x,g₀ x ∂((sP:ℝ≥0∞) • (A:Measure PositivePath)))=_
      rw [integral_smul_measure,ENNReal.coe_toReal,Complex.real_smul]
      rfl
    exact hEq.symm ▸ h
  let : ∀ n,SFinite (ν n) := fun n ↦ inferInstance
  have hJoint := tendsto_integral_crossoverFinitePath_jointWeightedMovingTests σPₙ R hR hFinPos hA' hPos
    ν (B:Measure CompactPath) Y hY vU hVU v₀ hV₀ hI₀ (by positivity) hIntU hTight' hWeak ψ
    ψn hψn hP hBound hNear
  refine hJoint.congr' ?_
  filter_upwards [hFinPos,hIntU] with n hFin_n hI_n
  let : IsFiniteMeasure (σPₙ n) := ⟨hFin_n⟩
  let vTest' (z : Ω n×(Fin (l n)→X)) := vTest n z*u n z.1
  have hLocal : Measurable (fun z : Ω n×(Fin (l n)→X) ↦ ψn n (R n z.2,Y n z.1)) :=
    (hψn n).comp (((hR n).comp measurable_snd).prodMk ((hY n).comp measurable_fst))
  have hI : Integrable (fun z : Ω n×(Fin (l n)→X) ↦ vU n z.1*ψn n (R n z.2,Y n z.1))
      ((ν n).prod (σPₙ n)) := by
    refine (((hI_n.1.comp_fst (σPₙ n)).norm).mul_const P).mono'
      (((hVU n).comp measurable_fst).mul hLocal).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound n _) (norm_nonneg _)
  change (∫ x,(∫ y,vU n y*ψn n (R n x,Y n y) ∂ν n) ∂σPₙ n)=
    ∫ z,vTest' z ∂(σUₙ n).prod (σPₙ n)
  rw [← integral_prod_symm _ hI]
  rw [show (σUₙ n).prod (σPₙ n)=((ν n).prod (σPₙ n)).withDensity (fun z ↦ wE n z.1) from
    prod_withDensity_left (by exact (((hw' n).ennreal_ofReal)))]
  have hMeasDensity : Measurable (fun z : Ω n×(Fin (l n)→X) ↦ wE n z.1) :=
    ((hw' n).ennreal_ofReal).comp measurable_fst
  rw [integral_withDensity_eq_integral_toReal_smul hMeasDensity (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change vU n z.1*ψn n (R n z.2,Y n z.1)=
      (ENNReal.ofReal (w n z.1)).toReal • (vTest n z*u n z.1)
    rw [hWeq,Complex.real_smul]
    unfold vU vTest
    ring

set_option maxHeartbeats 16000000 in
theorem exists_crossoverBulkHeatScalarFactor_joint_path_tests
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef)
      (anchor : ∀ n,Ω n→G), (∀ n,Measurable (anchor n)) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    let T : ℝ := τ/(2*(1-‖a₀‖^2)/3)
    let hT : 0<T := div_pos hτ (by linarith only [hA,hδ])
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ) (c : ℂ)
      (A Aref : FiniteMeasure PositivePath) (B : ProbabilityMeasure CompactPath)
      (cP : ℝ≥0) (cU : ℝ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ A≠0 ∧ 0<cP ∧ 0<cU ∧ A=cP • Aref ∧
      (∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n:ℝ) univ<⊤,
        Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n:ℝ) (hFin n))
          atTop (𝓝 Aref)) ∧
      CrossoverBulkCompactChartData (k+1) l q εU ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ x ∂(B:Measure CompactPath),x∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ εP,0<εP → εP≤ε₀ → ∀ ψ : (PositivePath×CompactPath)→ᵇℂ,
      let Cut n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : Ω n) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (q n) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
      let u (n : ℕ) (x : Ω n) := Complex.exp (crossoverBulkScalarAngularPhase (anchor n x) (Z n x))
      let v (n : ℕ) (x : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (Z n x))).im
      let Y (n : ℕ) (x : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (Z n x))
      let R (n : ℕ) (x : Fin (l n)→X) := crossoverClosedTangentStatePath (k+1) (l n)
        ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm x)
      Tendsto (fun n ↦ ∫ z,(v n z.2.1*ψ (R n z.2.2,Y n z.2.1))*u n z.2.1*
        (Cut n).indicator (f n) z ∂(ρ n).withDensity (d n))
        atTop (𝓝 (Complex.exp c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*
          (∫ x,(∫ y,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) y*ψ (x,y)
            ∂(B:Measure CompactPath)) ∂(A:Measure PositivePath)))) := by
  intro l W q t Ω ν μ hK anchor hAnchor κ ρ c₀ T hT
  obtain ⟨ε,ε₀,ζ,Z,b,c,A,Aref,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hANe,hcP,hcU,hScale,hRef,_,hChart,hB,hLoop,hTest⟩ :=
    exists_crossoverBulkHeatScalarFactor_moving_joint_path_tests (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hRatio hK anchor hAnchor
  refine ⟨ε,ε₀,ζ,Z,b,c,A,Aref,B,cP,cU,hε,hε₀,hζ,hZ,hb,hb₀,hANe,hcP,hcU,hScale,hRef,hChart,hB,hLoop,?_⟩
  intro εP hεP hCut ψ
  exact (hTest εP hεP hCut).2.2.2.2.2.2 ψ (fun _ ↦ ψ) (fun _ ↦ ψ.continuous.measurable) ‖ψ‖
    (norm_nonneg _) (fun _ ↦ ψ.norm_coe_le_norm) (fun _ _ _ he ↦ .of_forall fun _ z _ ↦ by simpa only [sub_self,norm_zero] using he.le)

end NHBandPoisson
