module

public import NHBandPoisson.CrossoverSourceJointMatrixDeterminant
public import NHBandPoisson.CrossoverPhysicalSampledDeterminant

/-! The joint shifted bridge law tested by the ideal determinant of
the physical normalized frames and closed angular heights. -/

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

local notation "P[" k "]" => Fin k×Fin k

set_option maxHeartbeats 12000000 in
theorem exists_tendsto_crossoverSource_jointShiftedBridge_physicalIdealTests_on_regularChart
    (k : ℕ) (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n,‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (1+L n) (‖a n‖^2) (W n) univ<⊤)
    (A₁ : M[k+1]) (hA₁ : A₁.trace=0) (hUpper : A₁.IsUpperTriangular)
    (d : Fin (k+1)→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (u₀ : G[k+1]) (cN : ℕ→ℂ) (c : ℂ) (hc : Tendsto cN atTop (𝓝 c)) :
    let Z₀ := crossoverTensorSource (Matrix.diagonal d) A₁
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
      let E n (x : State[k+1]) (u : Path[k+1]) :=
        crossoverPhysicalTensorPaths u₀ Z₀ (cN n) (crossoverPhysicalStateGram (l n) x) u
      let E₀ (x : State[k+1]) (u : Path[k+1]) :=
        crossoverPhysicalTensorPaths u₀ Z₀ c (crossoverPhysicalLimitGram x) u
      Tendsto (fun n ↦ ∫ x,(b n x:ℂ)*(∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*Complex.exp (F n u)*
          f (crossoverBlockEulerSampledDeterminant (l n) (E n (P n x) (Y n u)).1 (E n (P n x) (Y n u)).2) ∂ν n)
        ∂(μ n:Measure U[k+1,l n])) atTop
        (𝓝 ((Real.exp (pPlus+pUnitary):ℂ)*
          (∫ x,crossoverSourcePositiveContinuumWeight A₁ x*
            (∫ y,Complex.exp (O y)*f (crossoverBlockEulerResponseDeterminant (E₀ x y).1 (E₀ x y).2)
              ∂(B:Measure Path[k+1])) ∂(Q:Measure State[k+1])))) := by
  intro Z₀ l q t μ P b Ω ν T S e
  let I := P[k+1]⊕P[k+1]
  let _ : NeZero (Fintype.card I) :=
    ⟨Fintype.card_ne_zero⟩
  let K := C(unitInterval,Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ)
  let lift (x : State[k+1]×Path[k+1]) : K×K :=
    crossoverPhysicalTensorPaths u₀ Z₀ c (crossoverPhysicalLimitGram x.1) x.2
  let liftN (n : ℕ) (x : State[k+1]×Path[k+1]) : K×K :=
    crossoverPhysicalTensorPaths u₀ Z₀ (cN n) (crossoverPhysicalStateGram (l n) x.1) x.2
  have hPath := continuous_crossoverPhysicalTensorPaths u₀ Z₀
  have hLift : Continuous lift := hPath.comp (continuous_const.prodMk
    ((continuous_crossoverPhysicalLimitGram.comp continuous_fst).prodMk continuous_snd))
  have hN (n : ℕ) : Measurable (liftN n) := (hPath.comp (continuous_const.prodMk
    (((continuous_crossoverPhysicalStateGram (l n)).comp continuous_fst).prodMk continuous_snd))).measurable
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ by dsimp [l]; omega) hL
  have hMove (m : ℕ→ℕ) (x : ℕ→State[k+1]×Path[k+1]) (x₀ : State[k+1]×Path[k+1])
      (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop (𝓝 x₀)) :
      Tendsto (fun n ↦ liftN (m n) (x n)) atTop (𝓝 (lift x₀)) := by
    have hG := tendsto_crossoverPhysicalStateGram_varying (l ∘ m) (hl.comp hm) (fun n ↦ (x n).1) x₀.1
      (continuous_fst.continuousAt.tendsto.comp hx)
    have hy := continuous_snd.continuousAt.tendsto.comp hx
    exact hPath.continuousAt.tendsto.comp ((hc.comp hm).prodMk_nhds (hG.prodMk_nhds hy))
  exact exists_tendsto_crossoverSource_jointShiftedBridge_matrixDeterminantTests_on_regularChart
    k a hq₀ hδ hδ' hBulk hQL L W hL hW hWide hτ hRatio hFin A₁ hA₁ hUpper d hd lift hLift liftN hN hMove

end NHBandPoisson
