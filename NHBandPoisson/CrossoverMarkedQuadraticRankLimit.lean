module

public import NHBandPoisson.CrossoverMarkedShearPathLimit
public import NHBandPoisson.CrossoverMarkedShearConditioning
public import NHBandPoisson.CrossoverQuadraticProposalLimit
public import NHBandPoisson.MarkedVaryingReadout

/-! A marked rank extension carries the lower path and its accumulated
return density through shear integration and terminal conditioning. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k × Fin 2
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Z[" k "]" => X[k] × C(unitInterval,ℝ)
local notation "D[" k "," n "]" => EuclideanSpace ℝ (Fin (n+1) × I[k])
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ

def crossoverQuadraticRankWithAccumulatedReturn (k l : ℕ) (q W : ℝ)
    (p : (Z[k] × ℝ) × D[k,l]) : X[k+1] × ℝ :=
  let r := crossoverQuadraticStateRankMap k l q W (p.1.1,p.2)
  (r.1,p.1.2 * r.2)

theorem measurable_crossoverQuadraticRankWithAccumulatedReturn (k l : ℕ) (q W : ℝ) :
    Measurable (crossoverQuadraticRankWithAccumulatedReturn k l q W) := by
  have h := (measurable_crossoverQuadraticStateRankMap k l q W).comp
    (measurable_fst.fst.prodMk (measurable_snd : Measurable (Prod.snd : (Z[k] × ℝ) × D[k,l] → D[k,l])))
  exact h.fst.prodMk (measurable_fst.snd.mul h.snd)

attribute [local irreducible] crossoverCyclicComplexDriverPaths crossoverGaussianBlockPrefixPath
  crossoverMatrixRowEndpointCrossMoment crossoverMatrixTerminalCoefficient crossoverMatrixTerminalRegressionPath

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 5600000 in
theorem exists_tendsto_crossoverMarkedQuadraticRankWithAccumulatedReturn
    {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [Nonempty M]
    (k : ℕ) (hk : 0 < k) (q : ℕ → ℝ) {q₀ δ τ : ℝ}
    (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (μ : ℕ → ProbabilityMeasure (Z[k] × ℝ)) {μ₀ : ProbabilityMeasure (Z[k] × ℝ)}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hPos : ∀ᵐ x : Z[k] × ℝ ∂(μ₀ : Measure _), 0 < x.2)
    (ρ : ∀ n, ProbabilityMeasure (M × ((Z[k] × ℝ) × D[k,l n]))) (G : ProbabilityMeasure M)
    (hMarg : ∀ n, (ρ n).map Prod.snd = (μ n).prod (crossoverQuadraticDriverLaw k (l n) (q n) (W n)))
    (hMarked : Tendsto (fun n ↦ (ρ n).map (Prod.map id (Prod.map id
        (crossoverCyclicComplexDriverPaths (k := k) (n := l n))))) atTop
      (𝓝 (G.prod (μ₀.prod (ProbabilityMeasure.pi (fun _ : I[k] ↦
        crossoverBrownianFreeDriverLaw (3 * (τ/2) / (2 * (1-q₀))))))))) :
    ∃ Q : ProbabilityMeasure (X[k+1] × ℝ), (∀ᵐ x : X[k+1] × ℝ ∂(Q : Measure _), 0 < x.2) ∧
      Tendsto (fun n ↦ (ρ n).map (Prod.map id (crossoverQuadraticRankWithAccumulatedReturn k (l n) (q n) (W n))))
        atTop (𝓝 (G.prod Q)) := by
  let Z := Z[k] × ℝ
  let t := 3 * (τ/2) / (2 * (1-q₀))
  let β := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
  let w (p : Z × unitInterval) := crossoverTriangularShearWeight k (p.1.1,p.2)
  have hw : Continuous w := (continuous_crossoverTriangularShearWeight k).comp
    (continuous_fst.fst.prodMk continuous_snd)
  have hTri (x : Z) (u : unitInterval) : (w (x,u)).IsLowerTriangular :=
    (crossoverTriangularShearWeight_lower_and_diag k (x.1,u)).1
  have hWgt (x : Z) (u : unitInterval) (i : Fin k) : 0 < (w (x,u) i i).re := by
    change 0 < (crossoverTriangularShearWeight k (x.1,u) i i).re
    rw [(crossoverTriangularShearWeight_lower_and_diag k (x.1,u)).2 i, Complex.ofReal_re]
    exact Real.exp_pos _
  let C (n : ℕ) (x : Z) := crossoverMatrixRowEndpointCrossMoment
    (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u)))
  let A n := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
  let A₀ := t • (1 : R[k])
  let T (n : ℕ) (p : Z × D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
    (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
  have hA : Tendsto A atTop (𝓝 A₀) :=
    tendsto_crossoverCyclicShearReferenceCovariance k l q W hq₀' hQL hRatio
  obtain ⟨F, hF, hU⟩ := exists_tendsto_crossoverMarkedContinuousShearLaw k μ hμ w hw q
    hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio ρ G hMarg hMarked
  obtain ⟨P₀, _, _, hC, hC₀, hDef, hSeq⟩ := exists_crossoverCyclicComplexShear_fiber_covariance
    k hk w hw hTri hWgt q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  let C₀ (x : Z) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
  let P := (μ₀.prod β).map F
  let Reg (D : R[k]) (C' : Z → C(unitInterval,R[k])) (p : Z × V[k]) :=
    (p.1,(crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C' p.1)) p.2,
      crossoverGaussianReturnDensityRatio D (C' p.1 1)))
  have hU' : Tendsto (fun n ↦ (ρ n).map (Prod.map id (T n))) atTop (𝓝 (G.prod P)) := hU
  have hR := tendsto_crossoverMarkedShearConditioning hU' C C₀ hC hC₀ hSeq
    (fun x ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hDef x).isUnit) A hA
  let Fit (p : Z × (V[k] × ℝ)) := crossoverQuadraticStateWithReturn k (p.1.1,p.2)
  let F₀ (p : Z × (V[k] × ℝ)) := ((Fit p).1,p.1.2 * (Fit p).2)
  let Fn (n : ℕ) (p : Z × (V[k] × ℝ)) :=
    (((Fit p).1.1,crossoverPathResample (l n) (Fit p).1.2),p.1.2 * (Fit p).2)
  have hFit : Continuous Fit := (continuous_crossoverQuadraticStateWithReturn k).comp
    (continuous_fst.fst.prodMk continuous_snd)
  have hFn (n : ℕ) : Measurable (Fn n) := by
    exact ((hFit.fst.fst.prodMk ((continuous_crossoverPathResample _).comp hFit.fst.snd)).prodMk
      (continuous_fst.snd.mul hFit.snd)).measurable
  have hF₀ : Continuous F₀ := hFit.fst.prodMk (continuous_fst.snd.mul hFit.snd)
  have hReg (d : R[k]) (c : Z → C(unitInterval,R[k])) (hc : Measurable c) : Measurable (Reg d c) := by
    have hCov : Measurable (fun p : Z × V[k] ↦ c p.1) := hc.comp measurable_fst
    have hReturn : Measurable (fun p : Z × V[k] ↦ crossoverGaussianReturnDensityRatio d (c p.1 1)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.div
      ((continuous_eval_const (1:unitInterval)).matrix_det.measurable.comp hCov))
    exact measurable_fst.prodMk ((continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
      ((measurable_crossoverMatrixTerminalCoefficient.comp hCov).prodMk measurable_snd)).prodMk hReturn)
  have hRegLim : Tendsto (fun n ↦ ((ρ n).map (Prod.map id (T n))).map (Prod.map id (Reg (A n) (C n))))
      atTop (𝓝 (G.prod (P.map (Reg A₀ C₀)))) := hR
  have h := tendsto_probabilityMeasure_map_prod_of_varying_readout hRegLim Fn hFn F₀ hF₀
    (fun ψ hψ x x₀ hx ↦ by
      have hL₁ := hFit.fst.fst.continuousAt.tendsto.comp hx
      have hL₂ := hFit.fst.snd.continuousAt.tendsto.comp hx
      have hWgt := hF₀.snd.continuousAt.tendsto.comp hx
      exact (hL₁.prodMk_nhds (tendsto_crossoverPathResample_of_tendsto (l ∘ ψ) (hL.comp hψ) hL₂)).prodMk_nhds hWgt)
  let Q := (P.map (Reg A₀ C₀)).map F₀
  have hFirst : ∀ᵐ p : Z × V[k] ∂(P : Measure _), 0 < p.1.2 := by
    have hPA : Tendsto (fun n ↦ (ρ n).map (fun p ↦ p.2.1)) atTop (𝓝 (P.map Prod.fst)) := by
      have hread (n : ℕ) : Measurable (T n) := by
        have hw' : Continuous (fun p : Z × D[k,l n] ↦ (fun (i : Fin (l n+1)) ↦
            gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ)) :=
          continuous_pi fun i ↦ continuous_gaussianComplexMatrixRealification.comp
            (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const)))
        exact (continuous_fst.prodMk
          (continuous_crossoverGaussianBlockPrefixPath_joint.comp (hw'.prodMk continuous_snd))).measurable
      let A (p : M × (Z × V[k])) := p.2.1
      have hAm : Measurable A := measurable_snd.fst
      have hProj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hU'
        (continuous_snd.fst : Continuous A)
      have hRight : (G.prod P).map A = P.map Prod.fst := by
        change (G.prod P).map (Prod.fst ∘ Prod.snd) = _
        rw [← probabilityMeasure_map_comp _ measurable_snd measurable_fst, ProbabilityMeasure.map_snd_prod]
      rw [hRight] at hProj
      refine hProj.congr fun n ↦ ?_
      exact probabilityMeasure_map_comp (ρ n) (measurable_id.prodMap (hread n)) hAm
    have hMarg' (n : ℕ) : (ρ n).map (fun p ↦ p.2.1) = μ n := by
      have he : (ρ n).map (fun p ↦ p.2.1) = ((ρ n).map Prod.snd).map Prod.fst :=
        ProbabilityMeasure.toMeasure_injective ((Measure.map_map measurable_fst measurable_snd).symm)
      rw [he, hMarg, ProbabilityMeasure.map_fst_prod]
    have he := tendsto_nhds_unique hPA (hμ.congr fun n ↦ (hMarg' n).symm)
    have hp : (P : Measure (Z × V[k])).map Prod.fst = (μ₀ : Measure Z) :=
      congrArg ProbabilityMeasure.toMeasure he
    have h := hPos
    rw [← hp, ae_map_iff measurable_fst.aemeasurable (measurableSet_lt measurable_const measurable_snd)] at h
    exact h
  have ht : 0 < t := by dsimp [t]; positivity
  have hDet : 0 < A₀.det := (Matrix.PosDef.smul Matrix.PosDef.one ht).det_pos
  have hQ : ∀ᵐ p : X[k+1] × ℝ ∂(Q : Measure _), 0 < p.2 := by
    change ∀ᵐ p : X[k+1] × ℝ ∂((P : Measure _).map (Reg A₀ C₀)).map F₀, 0 < p.2
    rw [Measure.map_map hF₀.measurable (hReg A₀ C₀ hC₀.measurable),
      ae_map_iff (hF₀.measurable.comp (hReg A₀ C₀ hC₀.measurable)).aemeasurable
        (measurableSet_lt measurable_const measurable_snd)]
    filter_upwards [hFirst] with p hp
    exact mul_pos hp (Real.sqrt_pos.mpr (div_pos hDet (hDef p.1).det_pos))
  refine ⟨Q, hQ, h.congr (fun n ↦ ?_)⟩
  have hT : Measurable (T n) := by
    have hw' : Continuous (fun p : Z × D[k,l n] ↦ (fun (i : Fin (l n+1)) ↦
        gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ)) :=
      continuous_pi fun i ↦ continuous_gaussianComplexMatrixRealification.comp
        (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const)))
    exact (continuous_fst.prodMk (continuous_crossoverGaussianBlockPrefixPath_joint.comp
      (hw'.prodMk continuous_snd))).measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_id.prodMap (hReg _ _ (hC n))) (measurable_id.prodMap hT),
    Measure.map_map (measurable_id.prodMap (hFn n))
      ((measurable_id.prodMap (hReg _ _ (hC n))).comp (measurable_id.prodMap hT))]
  rfl

end NHBandPoisson
