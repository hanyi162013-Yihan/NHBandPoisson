module

public import NHBandPoisson.CrossoverRandomShearMeshApproximation
public import NHBandPoisson.WeakProbabilityCoupledLimit
public import NHBandPoisson.CrossoverFrameFrozenPathWeight

/-! The shear row with continuous weights converges jointly with the
preceding layer. Its limiting path is constructed from the uniform
Brownian mesh sums on the same driver space. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×U[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])
local notation "H[" k "]" => (U[k]→C(unitInterval,ℝ))

set_option maxHeartbeats 8700000 in
theorem exists_tendsto_crossoverCyclicComplexContinuousShearLaw
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
      openBulkPathFromEndpoint
    let P₀ := μ₀.prod (ProbabilityMeasure.pi (fun _ : U[k] ↦ Q))
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let P (n : ℕ) := (μ n).prod (ν n)
    let s (n : ℕ) (i : Fin (l n+1)) := crossoverGridEndpoint (l n) i.castSucc
    let a (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
    let b (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
    let v (m : ℕ) (x : X) (j : Fin (m+1)) :=
      gaussianComplexMatrixRealification (w (x,a m j))ᴴ
    let F (m : ℕ) (x : X×H[k]) :=
      (x.1,crossoverMatrixMeshPath (a m) (b m) (v m x.1) x.2)
    let T (n : ℕ) (e : Fin (l n+1)→unitInterval) (x : X×D[k,l n]) :=
      (x.1,crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (w (x.1,e i))ᴴ) x.2)
    ∃ G : X×H[k]→X×V[k],Measurable G ∧
      TendstoInMeasure (P₀:Measure (X×H[k])) F atTop G ∧
      Tendsto (fun n ↦ (P n).map (T n (s n))) atTop (𝓝 (P₀.map G)) := by
  intro t Q P₀ ν P s a b v F T
  let r (m n : ℕ) (i : Fin (l n+1)) := a m (crossoverLatticeCell m (s n i))
  have hT (n : ℕ) (e : Fin (l n+1)→unitInterval) : Measurable (T n e) := by
    have hArg : Continuous (fun x : X×D[k,l n] ↦
        ((fun i ↦ gaussianComplexMatrixRealification (w (x.1,e i))ᴴ),x.2)) := by
      refine (continuous_pi fun i ↦ ?_).prodMk continuous_snd
      exact continuous_gaussianComplexMatrixRealification.comp
        (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const)))
    exact (continuous_fst.prodMk (continuous_crossoverGaussianBlockPrefixPath_joint.comp hArg)).measurable
  have hF (m : ℕ) : Measurable (F m) := by
    have hv : Continuous (v m) := continuous_pi fun j ↦
      continuous_gaussianComplexMatrixRealification.comp
        (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_id.prodMk continuous_const)))
    have ha : Continuous (fun x : X×H[k] ↦ ((a m,b m,v m x.1),x.2)) :=
      (continuous_const.prodMk (continuous_const.prodMk (hv.comp continuous_fst))).prodMk continuous_snd
    exact (continuous_fst.prodMk (continuous_crossoverMatrixMeshPath.comp ha)).measurable
  have h := crossoverCyclicComplexContinuousShear_mesh_approximation k μ hμ w hw
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  dsimp only at h
  exact exists_probabilityMeasure_map_limit_of_joint_coupled_approximants P P₀
    (fun n ↦ T n (s n)) (fun m n ↦ T n (r m n)) F (fun n ↦ hT n _) (fun _ n ↦ hT n _) hF h.1 h.2.1 h.2.2

set_option maxHeartbeats 9300000 in
theorem exists_tendsto_crossoverActualFrozenShearFreeLaw
    (k : ℕ) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (μ : (n : ℕ)→ProbabilityMeasure (GinibreTangentFrozenComponent k→RingIncrements (l n+1)))
    {μ₀ : ProbabilityMeasure (C(unitInterval,ℝ)×C(unitInterval,Fin k→Fin k→ℂ))}
    (hμ : Tendsto (fun n ↦ (μ n).map (crossoverFrameFrozenPaths k (l n))) atTop (𝓝 μ₀))
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let X := C(unitInterval,ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
      openBulkPathFromEndpoint
    let P₀ := μ₀.prod (ProbabilityMeasure.pi (fun _ : U[k] ↦ Q))
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    ∃ G : X×H[k]→X×V[k],Measurable G ∧
      Tendsto (fun n ↦ ((μ n).prod (ν n)).map (fun x ↦
        (crossoverFrameFrozenPaths k (l n) x.1,crossoverGaussianBlockPrefixPath
          (fun i ↦ gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight x.1 i)ᴴ) x.2)))
        atTop (𝓝 (P₀.map G)) := by
  intro X t Q P₀ ν
  let A (n : ℕ) := crossoverFrameFrozenPaths k (l n)
  have hA (n : ℕ) : Measurable (A n) := measurable_crossoverFrameFrozenPaths k (l n)
  obtain ⟨G,hG,_,h⟩ := exists_tendsto_crossoverCyclicComplexContinuousShearLaw
    k (fun n ↦ (μ n).map (A n)) hμ (crossoverFrameFrozenPathWeight k)
    (continuous_crossoverFrameFrozenPathWeight k) q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL
    W hW hτ hRatio
  refine ⟨G,hG,h.congr (fun n ↦ ?_)⟩
  let B (x : X×D[k,l n]) :=
    (x.1,crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification
      (crossoverFrameFrozenPathWeight k (x.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) x.2)
  have hB : Measurable B := by
    have hC : Continuous (fun x : X×D[k,l n] ↦
        ((fun (i : Fin (l n+1)) ↦ gaussianComplexMatrixRealification
          (crossoverFrameFrozenPathWeight k (x.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ),x.2)) := by
      refine (continuous_pi fun i ↦ ?_).prodMk continuous_snd
      exact continuous_gaussianComplexMatrixRealification.comp (continuous_id.matrix_conjTranspose.comp
        ((continuous_crossoverFrameFrozenPathWeight k).comp (continuous_fst.prodMk continuous_const)))
    exact (continuous_fst.prodMk (continuous_crossoverGaussianBlockPrefixPath_joint.comp hC)).measurable
  change (((μ n).map (A n)).prod (ν n)).map B=_
  have hId : (ν n).map id=ν n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
  have hP := ProbabilityMeasure.map_prod_map (μ n) (ν n) (hA n)
    (measurable_id : Measurable (id : D[k,l n]→D[k,l n]))
  rw [hId] at hP
  rw [hP]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hB ((hA n).prodMap measurable_id)]
  congr 1
  funext x
  change B (A n x.1,x.2)=_
  unfold B A
  simp_rw [crossoverFrameFrozenPathWeight_at_grid]

end NHBandPoisson
