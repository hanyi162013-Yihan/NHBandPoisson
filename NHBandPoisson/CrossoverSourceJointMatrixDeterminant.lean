module

public import NHBandPoisson.CrossoverSourceJointShiftedBridge
public import NHBandPoisson.CrossoverBlockEulerPathTest

/-! Joint source insertion for bounded tests of the full matrix path
determinant under continuous coefficient and readout fields. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k × Fin k))
local notation "State[" k "]" => (C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k→RingIncrements (l+1))

variable {r : ℕ} [NeZero r]
local notation "PC" => C(unitInterval,Matrix (Fin r) (Fin r) ℂ)

set_option maxHeartbeats 12000000 in
theorem exists_tendsto_crossoverSource_jointShiftedBridge_matrixDeterminantTests_on_regularChart
    (k : ℕ) (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n,‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (1+L n) (‖a n‖^2) (W n) univ<⊤)
    (A₁ : M[k+1]) (hA₁ : A₁.trace=0) (hUpper : A₁.IsUpperTriangular)
    (d : Fin (k+1)→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (lift : State[k+1]×Path[k+1]→PC×PC) (hLift : Continuous lift)
    (liftN : ℕ→State[k+1]×Path[k+1]→PC×PC) (hN : ∀ n,Measurable (liftN n))
    (hMove : ∀ (m : ℕ→ℕ) (x : ℕ→State[k+1]×Path[k+1]) (x₀ : State[k+1]×Path[k+1]),
      Tendsto m atTop atTop → Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n ↦ liftN (m n) (x n)) atTop (𝓝 (lift x₀))) :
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
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : ℂ→ᵇℂ,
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
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*Complex.exp (F n u)*f (crossoverBlockEulerSampledDeterminant (l n) (liftN n (P n x,Y n u)).1 (liftN n (P n x,Y n u)).2) ∂ν n)
        ∂(μ n:Measure U[k+1,l n])) atTop
        (𝓝 ((Real.exp (pPlus+pUnitary):ℂ)*
          (∫ x,crossoverSourcePositiveContinuumWeight A₁ x*
            (∫ y,Complex.exp (O y)*f (crossoverBlockEulerResponseDeterminant (lift (x,y)).1 (lift (x,y)).2) ∂(B:Measure Path[k+1])) ∂(Q:Measure State[k+1])))) := by
  intro l q t μ P b Ω ν T S e
  obtain ⟨σPlus,Q,ε₀,ζ,X,σUnitary,B,hσPlus,hε₀,hζ,hX,hNear,hTr,hTests⟩ :=
    exists_tendsto_crossoverSource_jointShiftedBridge_movingRegularChartTests k a hq₀ hδ hδ' hBulk hQL
      L W hL hW hWide hτ hRatio hFin A₁ hA₁ hUpper d hd
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ by dsimp [l]; omega) hL
  refine ⟨σPlus,Q,ε₀,ζ,X,σUnitary,B,hσPlus,hε₀,hζ,hX,hNear,hTr,?_⟩
  intro ε hε hε' f
  let g := f.compContinuous ⟨_,continuous_crossoverBlockEulerResponseDeterminant.comp hLift⟩
  let F (n : ℕ) (x : State[k+1]×Path[k+1]) :=
    f (crossoverBlockEulerSampledDeterminant (l n) (liftN n x).1 (liftN n x).2)
  have hF (n : ℕ) : Measurable (F n) :=
    f.continuous.measurable.comp ((continuous_crossoverBlockEulerSampledDeterminant (l n)).measurable.comp (hN n))
  refine hTests ε hε hε' g F hF ‖f‖ (norm_nonneg f) (fun _ _ ↦ f.norm_coe_le_norm _) ?_
  intro K hK η hη
  apply Filter.Eventually.mono
    (eventually_crossoverArc_uniformOn_compact_of_moving_paths g.continuous ?_ hK hη)
  · exact fun _ h z hz ↦ (h z hz).le
  · intro m x x₀ hm hx
    exact (f.continuous.tendsto _).comp <|
      tendsto_crossoverBlockEulerSampledDeterminant_response (l ∘ m) (hl.comp hm) (fun n ↦ liftN (m n) (x n))
        (lift x₀) (hMove m x x₀ hm hx)

end NHBandPoisson
