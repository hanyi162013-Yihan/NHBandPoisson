module

public import NHBandPoisson.CrossoverCenterVaryingSourceTests

/-! The actual ordinary factors, physical border, and left-edge
determinant now converge in the same bounded winding tests. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin (k+1)×Fin (k+1)))
local notation "FramePath[" k "]" => (C(unitInterval,Fin (k+1)→ℝ)×C(unitInterval,Fin (k+1)→Fin (k+1)→ℂ))

set_option maxHeartbeats 2300000 in
theorem exists_crossoverCenterJoint_winding_actualSourceDeterminantTests
    (k : ℕ) (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let t n := 3/(2*(W n:ℝ))
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    let cU := Real.exp (τ*((-14*(k+1:ℝ)^3+7*(k+1:ℝ))/48+(k+1:ℝ)^3/2))
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n])
      (B : ProbabilityMeasure Path[k]) (F : ProbabilityMeasure FramePath[k]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverCenterAngularChart (k+1) l δ ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ p ∂(B:Measure Path[k]),p∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ b,0<b → b≤δ →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))
      let ρ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let μ n := ((νU n).prod (ρ n)).prod (Q n)
      let γ n (ω : Ω n) := crossoverCompactDecodedChartIncrements (Z n ω)
      let Y n (a : G[k]) (ω : Ω n) := ginibreClosedHeightReadout a (γ n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) 0
        (ginibreCyclicCoordinateMatrix (Z n u))).im
      ∀ (a : G[k]) (d : Fin (k+1)→ℂ) (A : M[k]) (f fEdge : ℂ→ᵇℂ), UniformContinuous f →
        let D := Matrix.diagonal d
        let S n (z : (Ω n×(J[l n]→M[k]))×U[k,l n]) :=
          crossoverCenterOrdinaryAngularFactor d ((l n+1:ℝ)*W n) (W n-(k+1)) z.1.2 (Y n a z.1.1) *
            (Real.exp (-crossoverSourcePositiveFiniteCost (W n) A z.2):ℂ)
        let clip := crossoverComplexClip (crossoverCenterSourceWeightRadius d) (crossoverCenterSourceWeightRadius_pos d)
        let Elim (p : FramePath[k]) (u : Path[k]) :=
          crossoverPhysicalTensorPaths a (crossoverTensorSource D A)
            (Real.sqrt (crossoverBrownianTime τ)) (crossoverPhysicalLimitGram p) u
        Tendsto (fun n ↦ ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.1.2).toReal •
          (compactPhaseCharacter 1 (φ n z.1.1)*crossoverSourceCompactFlatPhase 0 (Z n z.1.1)*
          (clip (S n z)*f (crossoverCenterPhysicalBorderDeterminant z.2 (Y n a z.1.1) z.1.2 (W n) D A))*
          fEdge (crossoverCenterPhysicalEdgeRatioPhaseRemoved
            (X n z.2) (crossoverCenterPhysicalAngularLog a (Z n z.1.1)))) ∂μ n) atTop
          (𝓝 (fEdge c*(∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*
            (crossoverCenterSourceContinuumWeight a d A (z.2,z.1) *
              f (crossoverBlockEulerResponseDeterminant (Elim z.2 z.1).1 (Elim z.2 z.1).2))
            ∂(B:Measure Path[k]).prod (F:Measure FramePath[k])))) := by
  intro l t Ω ν Q T hT c cU
  obtain ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,_,hTests⟩ :=
    exists_crossoverCenterJoint_winding_movingSourceDeterminantTests k L W hL hW hWidth hτ hRatio
  refine ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,?_⟩
  intro b hb hbδ νU ρ μ γ Y X φ a d A f fEdge hf
  simpa only [BoundedContinuousFunction.coe_one,Pi.one_apply,mul_one,one_mul] using
    (hTests b hb hbδ).2.2 a (fun _ ↦ d) d (fun _ ↦ A) A
      tendsto_const_nhds tendsto_const_nhds (1 : Path[k]→ᵇℂ) (by simp) f fEdge hf

end NHBandPoisson
