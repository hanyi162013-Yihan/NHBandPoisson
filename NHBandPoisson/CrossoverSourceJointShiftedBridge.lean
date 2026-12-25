module

public import NHBandPoisson.CrossoverSourceCompactShiftedTests
public import NHBandPoisson.CrossoverSourceJointMovingTests

/-! The two exact translated reference factors can be used together in
every bounded continuous test of the positive and compact paths. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k × Fin k))
local notation "State[" k "]" => (C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k→RingIncrements (l+1))

set_option maxHeartbeats 18000000 in
theorem exists_tendsto_crossoverSource_jointShiftedBridge_movingRegularChartTests
    (k : ℕ) (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n,‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (1+L n) (‖a n‖^2) (W n) univ<⊤)
    (A₁ : M[k+1]) (hA₁ : A₁.trace=0) (hUpper : A₁.IsUpperTriangular)
    (d : Fin (k+1)→ℂ) (hd : (Matrix.diagonal d).trace=0) :
    let l n := 1+L n
    let q n := ‖a n‖^2
    let t n := ((W n:ℝ)*(2*(1-q n)/3))⁻¹
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let P n := crossoverClosedTangentStatePath (k+1) (l n)
    let b n (u : U[k+1,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u) *
      Real.exp (crossoverSourcePositiveShiftedExponent (W n:ℝ) (a n) A₁ u)
    let Ω n := Fin (l n+1)→G[k+1]
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let e n := (Real.sqrt ((W n:ℝ)*(l n+1:ℝ)))⁻¹
    ∃ (σPlus : ℝ≥0) (Q : ProbabilityMeasure State[k+1])
      (ε₀ : ℝ) (ζ : G[k+1]→M[k+1]) (X : ∀ n,Ω n→V[k+1,l n])
      (σUnitary : ℝ≥0) (B : ProbabilityMeasure Path[k+1]),
      (σPlus:ℝ)=crossoverPositiveWickVariance k q₀ ∧ 0<ε₀ ∧ Measurable ζ ∧
      (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Ω n),
        let prev := (finRotate (l n+1)).symm
        let α := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer prev α (1-α) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ (f : (State[k+1]×Path[k+1])→ᵇℂ)
        (ψ : ℕ→State[k+1]×Path[k+1]→ℂ), (∀ n,Measurable (ψ n)) →
        ∀ J : ℝ,0≤J → (∀ n z,‖ψ n z‖≤J) →
        (∀ K : Set (State[k+1]×Path[k+1]),IsCompact K → ∀ η>0,
          ∀ᶠ n in atTop,∀ z∈K,‖ψ n z-f z‖≤η) →
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
        (ginibreCyclicCoordinateMatrix (X n u))).im
      let γ n (u : Ω n) := crossoverCompactDecodedChartIncrements (X n u)
      let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
      let U n (u : Ω n) (i : Fin (l n+1)) := ginibreGroupIntervalProduct (γ n u) 0 i.val
      let F n (u : Ω n) := ((W n-(k+1:ℕ) : ℝ):ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ a n+(e n:ℂ)*d v) (U n u) i).trace -
          (ginibreRingRadialShift (fun _ ↦ a n) (U n u) i).trace)
      let O := crossoverSourceCompactOrbitalExponent (Matrix.diagonal d)
      let pPlus := τ*(-crossoverStationaryQuarticMean k q₀+(σPlus:ℝ)/2)
      let pUnitary := crossoverCompactLogAmplitudeLimit (k+1) T S q₀-τ*(σUnitary:ℝ)/2
      Tendsto (fun n ↦ ∫ x,(b n x:ℂ)*(∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*Complex.exp (F n u)*ψ n (P n x,Y n u) ∂ν n)
        ∂(μ n:Measure U[k+1,l n])) atTop
        (𝓝 ((Real.exp (pPlus+pUnitary):ℂ)*
          (∫ x,crossoverSourcePositiveContinuumWeight A₁ x*
            (∫ y,Complex.exp (O y)*f (x,y) ∂(B:Measure Path[k+1])) ∂(Q:Measure State[k+1])))) := by
  intro l q t μ P b Ω ν T S e
  let qMax := 1-δ
  have hqMax₀ : 0≤qMax := sub_nonneg.mpr hδ'
  have hqMax : qMax<1 := sub_lt_self _ hδ
  have hRange (n : ℕ) : q n∈Icc (0:ℝ) qMax := ⟨sq_nonneg _,hBulk n⟩
  have hqLim : q₀∈Icc (0:ℝ) qMax := ⟨hq₀,le_of_tendsto hQL (.of_forall hBulk)⟩
  have hCoeff (n : ℕ) : 0<2*(1-q n)/3 := by linarith only [(hRange n).2,hqMax]
  have hCoeff₀ : 0<2*(1-q₀)/3 := by linarith only [hqLim.2,hqMax]
  have hCoeffLim : Tendsto (fun n ↦ 2*(1-q n)/3) atTop (𝓝 (2*(1-q₀)/3)) :=
    ((hQL.const_sub 1).const_mul 2).div_const 3
  have hWr (n : ℕ) : 0<(W n:ℝ) := by exact_mod_cast hW n
  have ht (n : ℕ) : 0<t n := inv_pos.mpr (mul_pos (hWr n) (hCoeff n))
  have ht₀ : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hWide.atTop_mul_pos hCoeff₀ hCoeffLim)
  have hScale (n : ℕ) : (W n:ℝ)*(2*(1-q n)/3)*t n=1 :=
    mul_inv_cancel₀ (mul_pos (hWr n) (hCoeff n)).ne'
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,SFinite (ν n) := fun n ↦ by infer_instance
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ by dsimp [l]; omega) hL
  have hRatio' : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  have ha : ∀ᶠ n in atTop,‖a n‖≤1 := .of_forall fun n ↦
    le_of_sq_le_sq (by linarith only [hBulk n,hδ]) zero_le_one
  obtain ⟨σPlus,Q,hσPlus,hPos,hMass,hInt,hPosTest⟩ :=
    exists_tendsto_crossoverPositiveTrueNormalizedShiftedSourceTests k a hq₀ hδ hδ' hBulk hQL
      l W hl hW hWide hτ hRatio' hFin A₁ hA₁ hUpper
  obtain ⟨ε₀,ζ,X,σUnitary,B,hε₀,hζ,hX,hNear,hTr,_,hBridge,hTest⟩ :=
    exists_crossoverCompactBridge_shiftedSourceWeightedLaw_on_regularChart (k+1) (by omega)
      d hd hqMax₀ hqMax hqLim hτ zero_le_one q hQL hRange L hL t (fun n ↦ (W n:ℝ))
      ht ht₀ hWr hWide hScale hRatio a ha
  have hT : 0<T := div_pos hτ hCoeff₀
  obtain ⟨B',hB',hSupport',_⟩ := exists_crossoverCompactBridgeLoopLimit (k+1) (by omega) hT
  have hBB : B'=B := eq_of_crossoverCompactBridgeHasSchedules _ hT hB' hBridge
  have hSupport : ∀ᵐ p ∂(B:Measure Path[k+1]),
      ∀ s,p s∈range (crossoverCompactUnitaryEmbedding (k:=k+1)) := by
    rw [← hBB]
    exact hSupport'.mono fun _ hp ↦ hp.1
  refine ⟨σPlus,Q,ε₀,ζ,X,σUnitary,B,hσPlus,hε₀,hζ,hX,hNear,hTr,?_⟩
  intro ε hε hε' f ψ hψ J hJ hBound hMoving A Z φ γ Y U F O pPlus pUnitary
  let D n := (A n).indicator (fun u ↦ (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*Complex.exp (F n u))
  let D₀ (y : Path[k+1]) := (Real.exp pUnitary:ℂ)*Complex.exp (O y)
  let v₀ (x : State[k+1]) := Real.exp (-crossoverSourcePositiveContinuumCost A₁ x)
  have hv₀ : Measurable v₀ := (continuous_crossoverSourcePositiveContinuumCost A₁).measurable.neg.exp
  have hvI : Integrable v₀ (Q:Measure State[k+1]) :=
    (integrable_const (1:ℝ)).mono' hv₀.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg A₁ x)))
  have hb (n : ℕ) : Measurable (b n) :=
    (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp).mul
      ((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hA₁).exp)
  have hP (n : ℕ) : Measurable (P n) := measurable_crossoverClosedTangentStatePath _ _
  have hY (n : ℕ) : Measurable (Y n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
    (measurable_crossoverCompactDecodedChartIncrements.comp (hX n))
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have heq : A n = ⋂ i : Fin (l n+1), {u : Ω n | ginibreAngularStepEnergy (u i)<ε} := by
      ext u
      simp [A]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  obtain ⟨hDM,⟨M,hM,hDI,hTight⟩,hAngTest⟩ := hTest ε hε hε'
  have hD₀ : Measurable D₀ := (Complex.continuous_exp.comp
    (continuous_crossoverSourceCompactOrbitalExponent (Matrix.diagonal d))).measurable.const_mul _
  have hD₀I : Integrable D₀ (B:Measure Path[k+1]) := by
    let m := crossoverSourceCompactOrbitalWeight (Matrix.diagonal d)
    refine (integrable_const (Real.exp pUnitary*‖m‖)).mono' hD₀.aestronglyMeasurable ?_
    filter_upwards [hSupport] with y hy
    dsimp only [D₀]
    rw [← crossoverSourceCompactOrbitalWeight_eq_exp_of_unitary_path _ _ hy,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (m.norm_coe_le_norm y) (Real.exp_nonneg _)
  have hAng (g : Path[k+1]→ᵇℂ) : Tendsto (fun n ↦ ∫ u,D n u*g (Y n u) ∂ν n) atTop
      (𝓝 (∫ y,D₀ y*g y ∂(B:Measure Path[k+1]))) := by
    have h : Tendsto (fun n ↦ ∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*g (Y n u)*Complex.exp (F n u) ∂ν n)
        atTop (𝓝 ((Real.exp pUnitary:ℂ)*(∫ y,Complex.exp (O y)*g y ∂(B:Measure Path[k+1])))) := hAngTest g
    rw [← integral_const_mul] at h
    have hEq : (∫ y,(Real.exp pUnitary:ℂ)*(Complex.exp (O y)*g y) ∂(B:Measure Path[k+1]))=
        (∫ y,D₀ y*g y ∂(B:Measure Path[k+1])) :=
      integral_congr_ae (.of_forall fun y ↦ (mul_assoc _ _ _).symm)
    rw [hEq] at h
    apply h.congr
    intro n
    rw [← integral_indicator (hA n)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u∈A n
    · simp only [D,Set.indicator_of_mem hu]
      ring
    · simp only [D,Set.indicator_of_notMem hu,zero_mul]
  have hJoint := tendsto_integral_crossoverSource_jointTiltedMovingTests
    (fun n ↦ (μ n:Measure U[k+1,l n])) (Q:Measure State[k+1]) P hP b hb
    (fun n x ↦ by dsimp only [b]; positivity) v₀ hv₀ (fun _ ↦ Real.exp_nonneg _) hvI hPos
    hInt hMass hPosTest ν (B:Measure Path[k+1]) Y hY D hDM D₀ hD₀ hD₀I hM hDI hTight hAng f ψ hψ hJ hBound hMoving
  have hEq : (Real.exp pPlus:ℂ)*
      (∫ x,(v₀ x:ℂ)*(∫ y,D₀ y*f (x,y) ∂(B:Measure Path[k+1])) ∂(Q:Measure State[k+1])) =
      (Real.exp (pPlus+pUnitary):ℂ)*(∫ x,crossoverSourcePositiveContinuumWeight A₁ x*
        (∫ y,Complex.exp (O y)*f (x,y) ∂(B:Measure Path[k+1])) ∂(Q:Measure State[k+1])) := by
    simp_rw [D₀,mul_assoc,integral_const_mul]
    simp_rw [mul_left_comm (↑(v₀ _):ℂ) (↑(Real.exp pUnitary):ℂ)]
    rw [integral_const_mul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
    rfl
  change Tendsto (fun n ↦ ∫ x,(b n x:ℂ)*(∫ y,D n y*ψ n (P n x,Y n y) ∂ν n)
    ∂(μ n:Measure U[k+1,l n])) atTop (𝓝 ((Real.exp pPlus:ℂ)*
      (∫ x,(v₀ x:ℂ)*(∫ y,D₀ y*f (x,y) ∂(B:Measure Path[k+1])) ∂(Q:Measure State[k+1])))) at hJoint
  rw [hEq] at hJoint
  apply hJoint.congr
  intro n
  refine integral_congr_ae (.of_forall fun x ↦ congrArg ((b n x:ℂ)* ·) ?_)
  rw [← integral_indicator (hA n)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y∈A n
  · simp only [D,Set.indicator_of_mem hy]
  · simp only [D,Set.indicator_of_notMem hy,zero_mul]

set_option maxHeartbeats 6500000 in
theorem exists_tendsto_crossoverSource_jointShiftedBridge_regularChartTests
    (k : ℕ) (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n,‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (1+L n) (‖a n‖^2) (W n) univ<⊤)
    (A₁ : M[k+1]) (hA₁ : A₁.trace=0) (hUpper : A₁.IsUpperTriangular)
    (d : Fin (k+1)→ℂ) (hd : (Matrix.diagonal d).trace=0) :
    let l n := 1+L n
    let q n := ‖a n‖^2
    let t n := ((W n:ℝ)*(2*(1-q n)/3))⁻¹
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let P n := crossoverClosedTangentStatePath (k+1) (l n)
    let b n (u : U[k+1,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u) *
      Real.exp (crossoverSourcePositiveShiftedExponent (W n:ℝ) (a n) A₁ u)
    let Ω n := Fin (l n+1)→G[k+1]
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let e n := (Real.sqrt ((W n:ℝ)*(l n+1:ℝ)))⁻¹
    ∃ (σPlus : ℝ≥0) (Q : ProbabilityMeasure State[k+1])
      (ε₀ : ℝ) (ζ : G[k+1]→M[k+1]) (X : ∀ n,Ω n→V[k+1,l n])
      (σUnitary : ℝ≥0) (B : ProbabilityMeasure Path[k+1]),
      (σPlus:ℝ)=crossoverPositiveWickVariance k q₀ ∧ 0<ε₀ ∧ Measurable ζ ∧
      (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Ω n),
        let prev := (finRotate (l n+1)).symm
        let α := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer prev α (1-α) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : (State[k+1]×Path[k+1])→ᵇℂ,
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
        (ginibreCyclicCoordinateMatrix (X n u))).im
      let γ n (u : Ω n) := crossoverCompactDecodedChartIncrements (X n u)
      let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
      let U n (u : Ω n) (i : Fin (l n+1)) := ginibreGroupIntervalProduct (γ n u) 0 i.val
      let F n (u : Ω n) := ((W n-(k+1:ℕ) : ℝ):ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ a n+(e n:ℂ)*d v) (U n u) i).trace -
          (ginibreRingRadialShift (fun _ ↦ a n) (U n u) i).trace)
      let O := crossoverSourceCompactOrbitalExponent (Matrix.diagonal d)
      let pPlus := τ*(-crossoverStationaryQuarticMean k q₀+(σPlus:ℝ)/2)
      let pUnitary := crossoverCompactLogAmplitudeLimit (k+1) T S q₀-τ*(σUnitary:ℝ)/2
      Tendsto (fun n ↦ ∫ x,(b n x:ℂ)*(∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*Complex.exp (F n u)*f (P n x,Y n u) ∂ν n)
        ∂(μ n:Measure U[k+1,l n])) atTop
        (𝓝 ((Real.exp (pPlus+pUnitary):ℂ)*
          (∫ x,crossoverSourcePositiveContinuumWeight A₁ x*
            (∫ y,Complex.exp (O y)*f (x,y) ∂(B:Measure Path[k+1])) ∂(Q:Measure State[k+1])))) := by
  intro l q t μ P b Ω ν T S e
  obtain ⟨σPlus,Q,ε₀,ζ,X,σUnitary,B,hσPlus,hε₀,hζ,hX,hNear,hTr,hTests⟩ :=
    exists_tendsto_crossoverSource_jointShiftedBridge_movingRegularChartTests k a hq₀ hδ hδ' hBulk hQL
      L W hL hW hWide hτ hRatio hFin A₁ hA₁ hUpper d hd
  refine ⟨σPlus,Q,ε₀,ζ,X,σUnitary,B,hσPlus,hε₀,hζ,hX,hNear,hTr,?_⟩
  intro ε hε hε' f
  exact hTests ε hε hε' f (fun _ ↦ f) (fun _ ↦ f.continuous.measurable) ‖f‖
    (norm_nonneg _) (fun _ ↦ f.norm_coe_le_norm) (fun _ _ η hη ↦ .of_forall fun _ z _ ↦ by
      rw [sub_self,norm_zero]
      exact hη.le)

end NHBandPoisson

