module

public import NHBandPoisson.CrossoverCompactBridgePressure

/-! The compact pressure is strictly positive. Dividing the weighted
tests by the exact partition integral gives the decoded bridge law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

set_option maxHeartbeats 5800000 in
theorem exists_tendsto_crossoverCompactBridge_normalizedDecodedPathTests
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Set.Icc (0:ℝ) qMax) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Set.Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ u,(ζ u).IsHermitian) ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Fin (l n+1)→G[k]),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ →
      let A n : Set (Fin (l n+1)→G[k]) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Fin (l n+1)→G[k]) := crossoverCompactChartLogAmplitude
        (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Fin (l n+1)→G[k]) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let I n (f : BoundedContinuousFunction Path[k] ℂ) := ∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
          f (crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (X n u))) ∂ν n
      let I₁ n := I n (BoundedContinuousFunction.const Path[k] (1:ℂ))
      Tendsto I₁ atTop (𝓝 (Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)) ∧
      ∀ f : BoundedContinuousFunction Path[k] ℂ,
        Tendsto (fun n ↦ I n f/I₁ n) atTop (𝓝 (∫ p,f p ∂(B:Measure Path[k]))) := by
  intro l ν T S hT
  obtain ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hHerm,hX,hLog,hTr,hBridge,hTests⟩ :=
    exists_tendsto_crossoverCompactBridge_weightedHeatAndDecodedPathTests k hk hqMax₀ hqMax₁
      hq₀ hτ q hq hRange L hL t W ht ht₀ hW hScale hRatio
  refine ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hHerm,hX,hLog,hTr,hBridge,?_⟩
  intro ε he hle A Z φ I I₁
  let c := Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2)
  have hc : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hI (f : BoundedContinuousFunction Path[k] ℂ) :
      Tendsto (fun n ↦ I n f) atTop (𝓝 ((c:ℂ)*(∫ p,f p ∂(B:Measure Path[k])))) :=
    (hTests ε he hle f).2
  have hDen : Tendsto I₁ atTop (𝓝 (c:ℂ)) := by
    change Tendsto (fun n ↦ I n (BoundedContinuousFunction.const Path[k] (1:ℂ))) atTop (𝓝 ↑c)
    simpa [measureReal_def] using hI (BoundedContinuousFunction.const Path[k] (1:ℂ))
  refine ⟨hDen,fun f ↦ ?_⟩
  have h := (hI f).div hDen hc
  rw [mul_comm (c:ℂ),mul_div_cancel_right₀ _ hc] at h
  exact h

end NHBandPoisson
