module

public import NHBandPoisson.CrossoverQuadraticRankReadout
public import NHBandPoisson.CrossoverFrameShearGraphLaw

/-! For each frozen preceding frame and log diagonal, the actual Schur
row kernel gives the terminal-projected Gaussian path extension. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "U[" k "," l "]" => GinibreHermitianComponent k→RingIncrements (l+1)
local notation "I[" k "]" => Fin k×Fin 2
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])

set_option maxHeartbeats 6900000 in
theorem lintegral_crossoverQuadraticFrameRankKernel
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (u : U[k,l]) (b : RingIncrements (l+1)) (f : X[k+1]→ℝ≥0∞) (hf : Measurable f) :
    let x := ginibreFrameQuadraticReadoutEquiv k l u
    let a := ringFreeIncrements b
    let K := ginibreCyclicComplexRowCovariance l q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
    let T := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (ginibreFrameClosingRowWeight a x i)ᴴ)
    let C := crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw K (ginibreFrameClosingRowWeight a x))
    let G := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C)
    let ν := multivariateGaussian (0:D[k,l]) (crossoverCyclicProperComplexDriverCovariance k l q W)
    let p := (crossoverClosedTangentStatePath k l u,ringIncrementPathReadout (l+1) (1/2) b)
    let B (y : V[k]) := crossoverQuadraticStateExtend k (p,y)
    (∫⁻ w, f (crossoverClosedTangentStatePath (k+1) l
      ((ginibreFrameQuadraticReadoutEquiv (k+1) l).symm (ginibreFrameRankAssemble x a w)))
        ∂ginibreFrameConditionedRowKernel K hK (a,x))=
      ∫⁻ z, f ((B (G (T z))).1,crossoverPathResample l (B (G (T z))).2) ∂ν := by
  intro x a K hK T C G ν p B
  let μ := ginibreFrameConditionedRowKernel K hK (a,x)
  let F := ginibreFrameFullConditionedRowSiteReadout a x
  let g (y : V[k]) := f ((B y).1,crossoverPathResample l (B y).2)
  have hB : Continuous B := (continuous_crossoverQuadraticStateExtend k).comp (continuous_const.prodMk continuous_id)
  have hg : Measurable g := hf.comp
    (hB.fst.prodMk ((continuous_crossoverPathResample l).comp hB.snd)).measurable
  have hF : Measurable F :=
    (euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex l k)).continuous.measurable.comp
      (measurable_ginibreFrameFullConditionedRowReadout a x)
  have hT : Measurable T := T.continuous.measurable
  have hG : Measurable G := ((continuous_crossoverMatrixTerminalRegressionPath).comp
    (continuous_const.prodMk continuous_id)).measurable
  have hProj : (μ.map F).map T=ν.map (G∘T) :=
    crossoverFrameConditionedShearPathLaw_eq_terminalProjection hq hδ hBulk hW a x
  calc
    _ = ∫⁻ w,g (T (F w)) ∂μ := by
      apply lintegral_congr
      intro w
      exact congrArg f (crossoverQuadraticClosedArrayState_eq_row k l u b w)
    _ = ∫⁻ y,g y ∂((μ.map F).map T) := by
      rw [lintegral_map hg hT]
      exact (lintegral_map (hg.comp hT) hF).symm
    _ = _ := by rw [hProj,lintegral_map hg (hG.comp hT)]; rfl

end NHBandPoisson
