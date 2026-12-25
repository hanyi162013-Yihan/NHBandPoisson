module

public import NHBandPoisson.CrossoverSourceJointCausalDeterminant
public import NHBandPoisson.CrossoverSourceRankOneArcFieldReadout

/-! The rank-one ideal physical border can be integrated against the two
exact regular-chart reference factors by the sampled causal limit. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped NNReal Topology ComplexConjugate ComplexOrder BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "G" => ComplexUnitary (Fin 1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "V[" l "]" => (Fin (l+1) × (Fin 1 × Fin 1) → ℝ)
local notation "Path" => C(unitInterval,EuclideanSpace ℂ (Fin 1 × Fin 1))
local notation "State" => (C(unitInterval,Fin 1→ℝ)×C(unitInterval,Fin 1→Fin 1→ℂ))
local notation "U[" l "]" => (GinibreHermitianComponent 1→RingIncrements (l+1))

private theorem crossoverSourceRankOneShiftedExponent_zero {l : ℕ}
    (W : ℝ) (a : ℂ) (x : U[l]) :
    crossoverSourcePositiveShiftedExponent W a (0:M) x=0 := by
  let H := ginibreFramePhysicalPrefix x
  let F := ginibreFrameSiteMass H
  let S := ginibreFrameSmoothedMass (finRotate (l+1)) H
  have hS (i : Fin (l+1)) : (S i).IsHermitian :=
    (ginibreFrameSmoothedMass_posDef H (ginibreFramePhysicalPrefix_isUnit_det x) i).isHermitian
  have hF (i : Fin (l+1)) : (F i).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have h := ginibreSchurFrameCost_add_scalar F S (0:M) a hF hS
  have hP : ginibreSchurFramePairing F S (0:M) 1=0 := by simp [ginibreSchurFramePairing]
  have hCost : ginibreSchurFrameCost F S (0:M)=0 := by
    simp [ginibreSchurFrameCost,ginibreSchurFramePairing]
  have hEq : ginibreRingPhysicalSchurCost x (a • (1:M))=‖a‖^2*ginibreRingPhysicalSchurCost x 1 := by
    change ginibreSchurFrameCost F S (a • (1:M))=‖a‖^2*ginibreSchurFrameCost F S 1
    simpa only [add_zero,hP,hCost,Complex.zero_re,mul_zero] using h
  simp only [crossoverSourcePositiveShiftedExponent,smul_zero,add_zero,hEq,sub_self,mul_zero]

private theorem crossoverSourceRankOneContinuumWeight_zero (x : State) :
    crossoverSourcePositiveContinuumWeight (0:M) x=1 := by
  have h : crossoverSourcePositiveStateTrace (0:M) x=0 := by
    ext u
    change (((0:M)ᴴ * _ * 0 * _).trace)=0
    simp
  change (Real.exp (-crossoverSourcePositiveContinuumCost (0:M) x):ℂ)=1
  simp [crossoverSourcePositiveContinuumCost,h,crossoverSourcePathIntegral]

private theorem crossoverSourceRankOneOrbitalExponent_zero (x : Path) :
    crossoverSourceCompactOrbitalExponent (Matrix.diagonal (0:Fin 1→ℂ)) x=0 := by
  have h : crossoverSourceCompactOrbitalReadout (Matrix.diagonal (0:Fin 1→ℂ))
      (crossoverSourceCompactPathDecode x)=0 := by
    ext u
    simp [crossoverSourceCompactOrbitalReadout]
  unfold crossoverSourceCompactOrbitalExponent
  rw [h]
  simp [crossoverSourcePathIntegral]

set_option maxHeartbeats 18000000 in
theorem exists_tendsto_crossoverSource_rankOneIdealPhysicalArcTests
    (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n,‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure 0 (1+L n) (‖a n‖^2) (W n) univ<⊤)
    {r s : ℂ} (hrs : r*s≠0) (c : ℕ→ℂ)
    (hr : Tendsto (fun n ↦ -c n/(1/((1+L n+1:ℕ):ℂ))) atTop (𝓝 r))
    (hs : Tendsto (fun n ↦ -((3/2:ℂ)*conj (c n))/(1/((1+L n+1:ℕ):ℂ))) atTop (𝓝 s))
    (span : ℝ) :
    let l n := 1+L n
    let q n := ‖a n‖^2
    let t n := ((W n:ℝ)*(2*(1-q n)/3))⁻¹
    let μ n := (crossoverQuadraticFrameArrayMeasure 0 (l n) (q n) (W n) (hFin n)).normalize
    let Ω n := Fin (l n+1)→G
    let ν n := ginibreSpectralHeatBridge 1 (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    ∃ (σPlus : ℝ≥0) (Q : ProbabilityMeasure State)
      (ε₀ : ℝ) (ζ : G→M) (X : ∀ n,Ω n→V[l n])
      (σUnitary : ℝ≥0) (B : ProbabilityMeasure Path),
      (σPlus:ℝ)=crossoverPositiveWickVariance 0 q₀ ∧ 0<ε₀ ∧ Measurable ζ ∧
      (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Ω n),
        let prev := (finRotate (l n+1)).symm
        let α := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer prev α (1-α) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : ℂ→ᵇℂ,
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
        (ginibreCyclicCoordinateMatrix (X n u))).im
      let γ n (u : Ω n) := crossoverCompactDecodedChartIncrements (X n u)
      let g n (i : Fin (l n+1)) := crossoverArcIntervalMark span (quadraticRingSiteTime i)
      let y n (u : Ω n) := crossoverSourceRankOneDecodedAngles (γ n u)
      let b n (x : U[l n]) := (x (.inl 0)).val
      let rPlus := τ*(-crossoverStationaryQuarticMean 0 q₀+(σPlus:ℝ)/2)
      let rUnitary := crossoverCompactLogAmplitudeLimit 1 T S q₀-τ*(σUnitary:ℝ)/2
      Tendsto (fun n ↦ ∫ x,(Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) x):ℂ)*
        (∫ u in A n,(Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*f (
          (crossoverRankOnePhysicalReciprocalJacobian (b n x):ℂ)*
          (crossoverArcIdealForwardPhysicalBorder (b n x) (y n u) (g n) (c n)).det/(3/2:ℂ)) ∂ν n)
        ∂(μ n:Measure U[l n])) atTop
        (𝓝 ((Real.exp (rPlus+rUnitary):ℂ)*
          (∫ x,(∫ u,f (crossoverArcPathResponse r s span (crossoverSourceRankOneArcFields (x,u)))
            ∂(B:Measure Path)) ∂(Q:Measure State)))) := by
  intro l q t μ Ω ν T S
  let rN n := -c n/(1/((l n+1:ℕ):ℂ))
  let sN n := -((3/2:ℂ)*conj (c n))/(1/((l n+1:ℕ):ℂ))
  obtain ⟨σPlus,Q,ε₀,ζ,X,σUnitary,B,hσPlus,hε₀,hζ,hX,hNear,hTr,hTests⟩ :=
    exists_tendsto_crossoverSource_jointShiftedBridge_causalDeterminantTests_on_regularChart
      0 a hq₀ hδ hδ' hBulk hQL L W hL hW hWide hτ hRatio hFin
      0 (by simp) (by intro i j hij; simp) 0 (by simp)
      crossoverSourceRankOneArcFields continuous_crossoverSourceRankOneArcFields hrs rN sN hr hs span
  refine ⟨σPlus,Q,ε₀,ζ,X,σUnitary,B,hσPlus,hε₀,hζ,hX,hNear,hTr,?_⟩
  intro ε hε hε' f A Z φ γ g y b rPlus rUnitary
  have h := hTests ε hε hε' f
  simp only [Nat.zero_add,crossoverSourceRankOneShiftedExponent_zero,Complex.exp_zero,Real.exp_zero,mul_one,
    Pi.zero_apply,mul_zero,add_zero,sub_self,Finset.sum_const_zero] at h
  let C (x : State) (u : Path) :=
    f (crossoverArcPathResponse r s span (crossoverSourceRankOneArcFields (x,u)))
  have hLimit : (∫ x,crossoverSourcePositiveContinuumWeight (0:M) x*
      (∫ u,Complex.exp (crossoverSourceCompactOrbitalExponent (Matrix.diagonal (0:Fin 1→ℂ)) u)*
        C x u ∂(B:Measure Path)) ∂(Q:Measure State)) =
      ∫ x,(∫ u,C x u ∂(B:Measure Path)) ∂(Q:Measure State) := by
    simp_rw [crossoverSourceRankOneContinuumWeight_zero,crossoverSourceRankOneOrbitalExponent_zero,
      Complex.exp_zero,one_mul]
  change Tendsto _ atTop (𝓝 ((Real.exp (rPlus+rUnitary):ℂ)*
    (∫ x,crossoverSourcePositiveContinuumWeight (0:M) x*
      (∫ u,Complex.exp (crossoverSourceCompactOrbitalExponent (Matrix.diagonal (0:Fin 1→ℂ)) u)*
        C x u ∂(B:Measure Path)) ∂(Q:Measure State)))) at h
  rw [hLimit] at h
  apply h.congr
  intro n
  apply integral_congr_ae
  refine .of_forall fun x ↦ congrArg ((Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) x):ℂ)* ·) ?_
  apply setIntegral_congr_fun
  · change MeasurableSet (A n)
    have heq : A n = ⋂ i : Fin (l n+1), {u : Ω n | ginibreAngularStepEnergy (u i)<ε} := by
      ext u
      simp [A]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  · intro u _
    have hRead := det_crossoverArcIdealForwardPhysicalBorder_eq_sourceGridFields
      x (γ n u) (y n u) span (c n) (crossoverSourceRankOne_prefix_eq_decodedAngles (γ n u))
    change (crossoverRankOnePhysicalReciprocalJacobian (b n x):ℂ)*
        (crossoverArcIdealForwardPhysicalBorder (b n x) (y n u) (g n) (c n)).det/(3/2:ℂ)=
      crossoverArcSampledPathBorder (rN n) (sN n) span
        (crossoverSourceRankOneArcFields
          (crossoverClosedTangentStatePath 1 (l n) x,crossoverCompactBridgeInterpolatedPath (l n) (γ n u))) (l n) at hRead
    change (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
      f (crossoverArcSampledPathBorder (rN n) (sN n) span
        (crossoverSourceRankOneArcFields
          (crossoverClosedTangentStatePath 1 (l n) x,crossoverCompactBridgeInterpolatedPath (l n) (γ n u))) (l n))=_
    rw [← hRead]

end NHBandPoisson
