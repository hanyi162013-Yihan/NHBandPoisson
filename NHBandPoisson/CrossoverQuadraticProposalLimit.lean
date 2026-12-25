module

public import NHBandPoisson.CrossoverQuadraticFrameProposal

/-! The exact finite quadratic proposal law converges before return
weighting. The continuum return factor is positive. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => X[k]×C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])

attribute [local irreducible] crossoverTriangularShearWeight crossoverGaussianBlockPrefixPath
  crossoverMatrixRowEndpointCrossMoment crossoverMatrixTerminalCoefficient
  crossoverMatrixTerminalRegressionPath crossoverCyclicShearReferenceCovariance

def crossoverQuadraticDriverLaw (k l : ℕ) (q W : ℝ) : ProbabilityMeasure D[k,l] :=
  ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k l q W),inferInstance⟩

set_option maxHeartbeats 4500000 in
private theorem continuous_crossoverQuadraticFreeRow (k l : ℕ) :
    Continuous (fun p : Z[k]×D[k,l] ↦ crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification
        (crossoverTriangularShearWeight k (p.1,crossoverGridEndpoint l i.castSucc))ᴴ) p.2) := by
  have hWgt : Continuous (fun p : Z[k]×D[k,l] ↦ fun i : Fin (l+1) ↦
      gaussianComplexMatrixRealification (crossoverTriangularShearWeight k (p.1,crossoverGridEndpoint l i.castSucc))ᴴ) := by
    apply continuous_pi
    intro i
    let M := Matrix (Fin k) (Fin k) ℂ
    let K (p : Z[k]×D[k,l]) : M := crossoverTriangularShearWeight k (p.1,crossoverGridEndpoint l i.castSucc)
    have hK : Continuous K := (continuous_crossoverTriangularShearWeight k).comp
      (continuous_fst.prodMk continuous_const)
    have hStar : Continuous (fun m : M ↦ mᴴ) := continuous_id.matrix_conjTranspose
    have hReal : Continuous (gaussianComplexMatrixRealification : M→R[k]) :=
      continuous_gaussianComplexMatrixRealification
    change Continuous (fun p ↦ gaussianComplexMatrixRealification (K p)ᴴ)
    exact hReal.comp (hStar.comp hK)
  let F (p : (Fin (l+1)→R[k])×D[k,l]) : V[k] := crossoverGaussianBlockPrefixPath p.1 p.2
  have hF : Continuous F := continuous_crossoverGaussianBlockPrefixPath_joint
  exact hF.comp (hWgt.prodMk continuous_snd)

private theorem measurable_crossoverQuadraticCovariance (k l : ℕ) (q W : ℝ) :
    Measurable (fun p : Z[k] ↦ crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k l q W (fun u ↦ crossoverTriangularShearWeight k (p,u)))) := by
    apply measurable_crossoverShearConditionalCovariance (crossoverQuadraticDriverLaw k l q W)
      (fun p : Z[k]×D[k,l] ↦ crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification
          (crossoverTriangularShearWeight k (p.1,crossoverGridEndpoint l i.castSucc))ᴴ) p.2)
    exact (continuous_crossoverQuadraticFreeRow k l).measurable

private theorem measurable_crossoverQuadraticCondition (k : ℕ) {C : Z[k]→C(unitInterval,R[k])}
    (hC : Measurable C) (A : R[k]) :
    Measurable (fun x : Z[k]×V[k] ↦ (x.1,
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C x.1)) x.2,
        crossoverGaussianReturnDensityRatio A (C x.1 1)))) := by
  have hB : Measurable (fun x : Z[k]×V[k] ↦ C x.1) := hC.comp measurable_fst
  have hCoef : Measurable (fun x : Z[k]×V[k] ↦ crossoverMatrixTerminalCoefficient (C x.1)) :=
    measurable_crossoverMatrixTerminalCoefficient.comp hB
  have hReg : Measurable (fun x : Z[k]×V[k] ↦
      crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C x.1)) x.2) :=
    continuous_crossoverMatrixTerminalRegressionPath.measurable.comp (hCoef.prodMk measurable_snd)
  have hEval : Continuous (fun f : C(unitInterval,R[k]) ↦ f 1) := by fun_prop
  have hDet : Measurable (fun x : Z[k]×V[k] ↦ (C x.1 1).det) :=
    continuous_id.matrix_det.measurable.comp (hEval.measurable.comp hB)
  have hRet : Measurable (fun x : Z[k]×V[k] ↦ crossoverGaussianReturnDensityRatio A (C x.1 1)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.div hDet)
  exact measurable_fst.prodMk (hReg.prodMk hRet)

theorem measurable_crossoverQuadraticStateRankMap (k l : ℕ) (q W : ℝ) :
    Measurable (crossoverQuadraticStateRankMap k l q W) := by
  have hG := continuous_crossoverQuadraticStateWithReturn k
  have hGrid : Measurable (crossoverQuadraticStateWithReturnGrid k l) :=
    ((hG.fst.fst.prodMk ((continuous_crossoverPathResample l).comp hG.fst.snd)).prodMk hG.snd).measurable
  unfold crossoverQuadraticStateRankMap
  apply hGrid.comp
  exact (measurable_crossoverQuadraticCondition k (measurable_crossoverQuadraticCovariance k l q W)
    (crossoverCyclicShearReferenceCovariance k l q W)).comp
    (continuous_fst.prodMk (continuous_crossoverQuadraticFreeRow k l)).measurable

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_crossoverQuadraticProposalLaw
    (k : ℕ) (hk : 0<k) (μ : ℕ→ProbabilityMeasure Z[k]) {μ₀ : ProbabilityMeasure Z[k]}
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let P (n : ℕ) := ((μ n).prod (crossoverQuadraticDriverLaw k (l n) (q n) (W n))).map
      (crossoverQuadraticStateRankMap k (l n) (q n) (W n))
    ∃ Q : ProbabilityMeasure (X[k+1]×ℝ), (∀ᵐ x : X[k+1]×ℝ ∂(Q:Measure (X[k+1]×ℝ)),0<x.2) ∧
      Tendsto P atTop (𝓝 Q) := by
  intro P
  obtain ⟨G,P₀,hG,hP₀,hC,hC₀,hDef,h⟩ :=
    exists_tendsto_crossoverTriangularClosureStateJointLaw k hk μ hμ q hq₀ hq₀' hδ hδ' hq hBulk hQL
      l hL W hW hτ hRatio
  dsimp only at hC hC₀ hDef h
  let t := 3*(τ/2)/(2*(1-q₀))
  let C (x : Z[k]) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
  let Q₀ := ((μ₀.prod (ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t))).map G)
  let F (x : Z[k]×V[k]) := (x.1,
    (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C x.1)) x.2,
      crossoverGaussianReturnDensityRatio (t • (1:R[k])) (C x.1 1)))
  let Q := (Q₀.map F).map (crossoverQuadraticStateWithReturn k)
  have hF : Measurable F := measurable_crossoverQuadraticCondition k hC₀.measurable _
  have hRead := (continuous_crossoverQuadraticStateWithReturn k).measurable
  have ht : 0<t := by unfold t; positivity
  have hDet : 0<(t • (1:R[k])).det := by rw [Matrix.det_smul,Matrix.det_one,mul_one]; positivity
  refine ⟨Q,?_,?_⟩
  · change ∀ᵐ x ∂(Measure.map (crossoverQuadraticStateWithReturn k) (Measure.map F ↑Q₀)),
      0<(x:X[k+1]×ℝ).2
    rw [ae_map_iff hRead.aemeasurable (measurableSet_lt measurable_const measurable_snd)]
    change ∀ᵐ x : Z[k]×(V[k]×ℝ) ∂(Measure.map F ↑Q₀),0<x.2.2
    rw [ae_map_iff hF.aemeasurable (measurableSet_lt measurable_const measurable_snd.snd)]
    exact ae_of_all _ fun x ↦ Real.sqrt_pos.mpr (div_pos hDet (hDef x.1).det_pos)
  · refine h.congr fun n ↦ ?_
    let w := crossoverTriangularShearWeight k
    let A := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
    let C' (x : Z[k]) := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u)))
    let T (p : Z[k]×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
    let J (x : Z[k]×V[k]) := (x.1,
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C' x.1)) x.2,
        crossoverGaussianReturnDensityRatio A (C' x.1 1)))
    let L := crossoverQuadraticStateWithReturnGrid k (l n)
    let R := (μ n).prod (crossoverQuadraticDriverLaw k (l n) (q n) (W n))
    have hT : Measurable T := (continuous_fst.prodMk (continuous_crossoverQuadraticFreeRow k (l n))).measurable
    have hJ : Measurable J := measurable_crossoverQuadraticCondition k (hC n) A
    have hG := continuous_crossoverQuadraticStateWithReturn k
    have hL : Measurable L := ((hG.fst.fst.prodMk ((continuous_crossoverPathResample (l n)).comp hG.fst.snd)).prodMk hG.snd).measurable
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map L (Measure.map J (Measure.map T ↑R))=
      Measure.map (crossoverQuadraticStateRankMap k (l n) (q n) (W n)) ↑R
    rw [Measure.map_map hJ hT,Measure.map_map hL (hJ.comp hT)]
    rfl

end NHBandPoisson
