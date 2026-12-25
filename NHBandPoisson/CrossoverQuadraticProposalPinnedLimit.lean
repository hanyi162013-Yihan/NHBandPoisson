module

public import NHBandPoisson.CrossoverCyclicShearPinnedDensityLimit
public import NHBandPoisson.CrossoverQuadraticProposalLimit

/-! The limiting positive quadratic proposal at each rank has the
explicit endpoint-conditioned row kernel, with the flat Gaussian
return used for normalization. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => X[k]×C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])

set_option maxHeartbeats 14000000 in
theorem exists_tendsto_crossoverQuadraticProposalLaw_with_pinned_density
    (k : ℕ) (hk : 0<k) (μ : ℕ→ProbabilityMeasure Z[k]) {μ₀ : ProbabilityMeasure Z[k]}
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let w := crossoverTriangularShearWeight k
    let t := 3*(τ/2)/(2*(1-q₀))
    let B := t • (1:R[k])
    let A (x : Z[k]) := t • crossoverBrownianShearIntegratedGram k (fun u ↦ w (x,u))
    let P (n : ℕ) := ((μ n).prod (crossoverQuadraticDriverLaw k (l n) (q n) (W n))).map
      (crossoverQuadraticStateRankMap k (l n) (q n) (W n))
    ∃ (P₀ : Z[k]→ProbabilityMeasure V[k]) (Q : ProbabilityMeasure (X[k+1]×ℝ)),
      Continuous P₀ ∧
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u)))
        atTop (𝓝 (P₀ x))) ∧
      Tendsto P atTop (𝓝 Q) ∧
      ∀ (φ : X[k+1]→ℝ≥0∞),Measurable φ →
        (∫⁻ x,ENNReal.ofReal x.2*φ x.1 ∂(Q:Measure (X[k+1]×ℝ))) =
          ∫⁻ x,ENNReal.ofReal (crossoverShearEndpointDensity (A x) 0/crossoverShearEndpointDensity B 0)*
            (∫⁻ f,φ (crossoverQuadraticStateExtend k (x,f))
              ∂(crossoverPathTerminalBridgeLaw (P₀ x) 0:Measure V[k])) ∂(μ₀:Measure Z[k]) := by
  intro w t B A P
  have hw : Continuous w := continuous_crossoverTriangularShearWeight k
  have hTri (x : Z[k]) (u : unitInterval) : (w (x,u)).IsLowerTriangular :=
    (crossoverTriangularShearWeight_lower_and_diag k (x,u)).1
  have hPos (x : Z[k]) (u : unitInterval) (i : Fin k) : 0<(w (x,u) i i).re := by
    rw [show w (x,u) i i=_ from (crossoverTriangularShearWeight_lower_and_diag k (x,u)).2 i,Complex.ofReal_re]
    exact Real.exp_pos _
  obtain ⟨F,R,hF,hMesh,hLimit,hRep⟩ := exists_tendsto_crossoverCyclicShearPinnedDensityLaw
    k hk μ hμ w hw hTri hPos q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  let G := crossoverQuadraticStateWithReturn k
  let Q := R.map G
  have hG := continuous_crossoverQuadraticStateWithReturn k
  have hRead := (continuous_crossoverQuadraticStateExtend k).measurable
  refine ⟨F,Q,hF,hMesh,?_,?_⟩
  · have h := tendsto_crossoverQuadraticStateWithReturnGrid k l hL hLimit
    refine h.congr fun n ↦ ?_
    let ν := crossoverQuadraticDriverLaw k (l n) (q n) (W n)
    let L := crossoverQuadraticStateWithReturnGrid k (l n)
    let U (p : Z[k]×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
    let C (x : Z[k]) := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u)))
    let S := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
    let J (p : Z[k]×V[k]) := (p.1,
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C p.1)) p.2,
        crossoverGaussianReturnDensityRatio S (C p.1 1)))
    have hArg : Continuous (fun p : Z[k]×D[k,l n] ↦
        (fun i : Fin (l n+1) ↦ gaussianComplexMatrixRealification
          (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ,p.2)) := by
      apply Continuous.prodMk _ continuous_snd
      exact continuous_pi fun i ↦ continuous_gaussianComplexMatrixRealification.comp
        (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const)))
    have hU : Measurable U :=
      (continuous_fst.prodMk (continuous_crossoverGaussianBlockPrefixPath_joint.comp hArg)).measurable
    have hC : Measurable C := measurable_crossoverShearConditionalCovariance ν (fun p ↦ (U p).2)
      (measurable_snd.comp hU)
    have hTerm : Measurable (fun p : Z[k]×V[k] ↦ (J p).2.1) :=
      continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
        ((measurable_crossoverMatrixTerminalCoefficient.comp (hC.comp measurable_fst)).prodMk measurable_snd)
    have hEval : Continuous (fun c : C(unitInterval,R[k]) ↦ (c 1).det) :=
      (continuous_eval_const (1:unitInterval)).matrix_det
    have hReturn : Measurable (fun p : Z[k]×V[k] ↦ (J p).2.2) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.div (hEval.measurable.comp
        (hC.comp measurable_fst)))
    have hJ : Measurable J := measurable_fst.prodMk (hTerm.prodMk hReturn)
    have hL' : Measurable L :=
      ((hG.fst.fst.prodMk ((continuous_crossoverPathResample (l n)).comp hG.fst.snd)).prodMk hG.snd).measurable
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map L (Measure.map J (Measure.map U ↑((μ n).prod ν)))=
      Measure.map (crossoverQuadraticStateRankMap k (l n) (q n) (W n)) ↑((μ n).prod ν)
    rw [Measure.map_map hJ hU,Measure.map_map hL' (hJ.comp hU)]
    rfl
  · intro φ hφ
    have hM : Measurable (fun p : X[k+1]×ℝ ↦ ENNReal.ofReal p.2*φ p.1) :=
      measurable_snd.ennreal_ofReal.mul (hφ.comp measurable_fst)
    change (∫⁻ x,ENNReal.ofReal x.2*φ x.1 ∂((R.map G):Measure (X[k+1]×ℝ)))=_
    rw [ProbabilityMeasure.toMeasure_map,lintegral_map hM hG.measurable]
    exact hRep (fun p ↦ φ (crossoverQuadraticStateExtend k p)) (hφ.comp hRead)

end NHBandPoisson
