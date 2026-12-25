module

public import NHBandPoisson.CrossoverBrownianShearJointBridge
public import NHBandPoisson.CrossoverContinuousShearLimit

/-! The joint lattice-to-Brownian shear limit retains the continuum
fiber law conditional on the preceding path. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])
local notation "H[" k "]" => I[k]→C(unitInterval,ℝ)

set_option maxHeartbeats 11000000 in
theorem exists_tendsto_crossoverCyclicComplexContinuousShearLaw_with_fibers
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (P : X→ProbabilityMeasure V[k]) :
    let t := 3*(τ/2)/(2*(1-q₀))
    (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u)))
      atTop (𝓝 (P x))) →
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let F (n : ℕ) (p : X×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
    ∃ G : X×H[k]→X×V[k],Measurable G ∧
      (∀ᵐ x ∂(μ₀:Measure X),Q.map (fun z ↦ G (x,z))=(P x).map (fun f ↦ (x,f))) ∧
      Tendsto (fun n ↦ ((μ n).prod (ν n)).map (F n)) atTop (𝓝 ((μ₀.prod Q).map G)) := by
  intro t hMesh Q ν F
  obtain ⟨G,hG,hProb,hTendsto⟩ := exists_tendsto_crossoverCyclicComplexContinuousShearLaw
    k μ hμ w hw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  let a (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
  let b (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
  let z (m : ℕ) (x : X) (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (x,a m j))ᴴ
  let R (m : ℕ) (p : X×H[k]) := (p.1,crossoverMatrixMeshPath (a m) (b m) (z m p.1) p.2)
  let K (x : X) := (P x).map (fun f ↦ (x,f))
  have hR (m : ℕ) : Measurable (R m) := by
    have hz : Continuous (z m) := continuous_pi fun j ↦
      continuous_gaussianComplexMatrixRealification.comp
        (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_id.prodMk continuous_const)))
    have hArg : Continuous (fun p : X×H[k] ↦ ((a m,b m,z m p.1),p.2)) :=
      (continuous_const.prodMk (continuous_const.prodMk (hz.comp continuous_fst))).prodMk continuous_snd
    exact (continuous_fst.prodMk (continuous_crossoverMatrixMeshPath.comp hArg)).measurable
  have hP' : TendstoInMeasure ((μ₀:Measure X).prod (Q:Measure H[k])) R atTop G := by
    rw [← ProbabilityMeasure.toMeasure_prod]
    exact hProb
  refine ⟨G,hG,ae_crossoverJointReadout_fiberLaw_of_mesh μ₀ Q R G hR hG hP' K ?_,hTendsto⟩
  intro x
  have hEmbed : Continuous (fun f : V[k] ↦ (x,f)) := continuous_const.prodMk continuous_id
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hMesh x) hEmbed).congr fun m ↦ ?_
  let U (f : H[k]) := crossoverMatrixMeshPath (a m) (b m) (z m x) f
  have hU : Measurable U := (crossoverMatrixMeshLinearMap (a m) (b m) (z m x)).continuous.measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change ((Q:Measure H[k]).map U).map (fun f : V[k] ↦ (x,f))=
    (Q:Measure H[k]).map (fun f ↦ R m (x,f))
  rw [Measure.map_map hEmbed.measurable hU]
  rfl

end NHBandPoisson
