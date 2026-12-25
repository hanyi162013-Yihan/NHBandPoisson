module

public import NHBandPoisson.CrossoverQuadraticRankKernel
public import NHBandPoisson.CrossoverQuadraticFrameRankStep

/-! In the exact quadratic reference measure the larger frame path
is integrated by the preceding path, one additive bridge, and the
terminal-projected Gaussian row with its return factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "U[" k "," l "]" => GinibreHermitianComponent k→RingIncrements (l+1)
local notation "Y[" k "," l "]" => Fin l→HermitianMatrixCoordinates k
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×(Fin k×Fin 2))

def crossoverQuadraticFrameRankMap (k l : ℕ) (q W : ℝ)
    (u : U[k,l]) (b : RingIncrements (l+1)) (z : D[k,l]) : X[k+1]×ℝ :=
  let x := ginibreFrameQuadraticReadoutEquiv k l u
  let a := ringFreeIncrements b
  let E := ginibreFrameClosingRowWeight a x
  let K := ginibreCyclicComplexRowCovariance l q W
  let T := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
  let C := crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw K E)
  let G := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C)
  let p := (crossoverClosedTangentStatePath k l u,ringIncrementPathReadout (l+1) (1/2) b)
  let F := crossoverQuadraticStateExtend k (p,G (T z))
  ((F.1,crossoverPathResample l F.2),ginibreRowConstraintDensityRatio K E)

set_option maxHeartbeats 8400000 in
theorem lintegral_crossoverQuadraticFramePath_rankStep
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (f : X[k+2]→ℝ≥0∞) (hf : Measurable f) :
    let ρ := quadraticRingGaussianIncrementLaw q W l
    let ν := multivariateGaussian (0:D[k+1,l]) (crossoverCyclicProperComplexDriverCovariance (k+1) l q W)
    let P := crossoverQuadraticFrameRankMap (k+1) l q W
    (∫⁻ y, f (crossoverClosedTangentStatePath (k+2) l y) ∂ginibreFrameQuadraticTangentMeasure (k+1) l q W)=
      ∫⁻ u, ∫⁻ b : RingIncrements (l+1), ENNReal.ofReal ((P u b 0).2)*
        (∫⁻ z,f (P u b z).1 ∂ν) ∂ρ ∂ginibreFrameQuadraticTangentMeasure k l q W := by
  intro ρ ν P
  let K := ginibreCyclicComplexRowCovariance l q W
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
  let κ := ginibreFrameConditionedRowKernel (k:=k+1) K hK
  let η := ginibreFrameHierarchicalRowKernel (k:=k+1) q W hK
  let σ := ginibreScalarTangentFreeLaw l q W
  let A := ginibreFrameQuadraticReadoutEquiv (k+1) l
  let B := ginibreFrameQuadraticReadoutEquiv (k+2) l
  let μ := ginibreFrameQuadraticTangentMeasure k l q W
  let μ' := ginibreFrameQuadraticTangentMeasure (k+1) l q W
  let g (y : Y[k+2,l]) := f (crossoverClosedTangentStatePath (k+2) l (B.symm y))
  have hg : Measurable g := hf.comp ((measurable_crossoverClosedTangentStatePath (k+2) l).comp B.symm.measurable)
  let S := Y[k+1,l]×(Fin l→ℝ)
  let V := Fin l→Fin (k+1)→ℂ
  let F (x : S×V) := g (ginibreFrameRankAssemble x.1.1 x.1.2 x.2)
  let d (x : S) := ENNReal.ofReal (ginibreRowConstraintDensityRatio K (ginibreFrameClosingRowWeight x.2 x.1))
  let h (x : S) := d x*(∫⁻ w,F (x,w) ∂η x)
  have hF : Measurable F := hg.comp measurable_ginibreFrameHierarchicalAssemble
  have hd : Measurable d := ((measurable_ginibreFrameConstraintDensityRatio K).comp measurable_swap).ennreal_ofReal
  have hh : Measurable h := hd.mul hF.lintegral_kernel_prod_right'
  let h₀ (x : Y[k+1,l]) := ∫⁻ a,h (x,a) ∂σ
  have h₀m : Measurable h₀ := hh.lintegral_prod_right'
  have hA := measurePreserving_ginibreFrameQuadraticReadoutEquiv (k:=k) (l:=l) hq hδ hδ' hBulk hW
  have hB := measurePreserving_ginibreFrameQuadraticReadoutEquiv (k:=k+1) (l:=l) hq hδ hδ' hBulk hW
  calc
    _ = ∫⁻ y,g y ∂μ'.map B := by
      rw [lintegral_map hg B.measurable]
      apply lintegral_congr
      intro y
      change f (crossoverClosedTangentStatePath (k+2) l y)=f (crossoverClosedTangentStatePath (k+2) l (B.symm (B y)))
      rw [B.symm_apply_apply]
    _ = ∫⁻ x,h₀ x ∂μ.map A := by
      rw [hB.map_eq,lintegral_ginibreFrameHierarchicalTilt_succ q W hK hg,hA.map_eq]
      rfl
    _ = ∫⁻ u,∫⁻ b : RingIncrements (l+1),h (A u,ringFreeIncrements b) ∂ρ ∂μ := by
      rw [lintegral_map h₀m A.measurable]
      apply lintegral_congr
      intro u
      have hU : Measurable (fun a ↦ h (A u,a)) := hh.comp (measurable_const.prodMk measurable_id)
      exact lintegral_map hU continuous_ringFreeIncrements.measurable
    _ = _ := by
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro b
      have H := lintegral_crossoverQuadraticFrameRankKernel (k+1) l hq hδ hBulk hW u b f hf
      change d (A u,ringFreeIncrements b)*(∫⁻ w,F ((A u,ringFreeIncrements b),w)
        ∂κ (ringFreeIncrements b,A u))=ENNReal.ofReal ((P u b 0).2)*(∫⁻ z,f (P u b z).1 ∂ν)
      exact congrArg (fun t ↦ d (A u,ringFreeIncrements b)*t) H

end NHBandPoisson
