module

public import NHBandPoisson.CrossoverMatrixShearMeshLimit

/-! A fixed shear mesh can be selected continuously from a previous
layer. Independence is used only for the new free Gaussian driver. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "U[" k "]" => Fin k×Fin 2
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])
local notation "E[" k "," n "]" => EuclideanSpace ℝ (Fin (n+1)×U[k])

set_option maxHeartbeats 8400000 in
theorem tendsto_crossoverCyclicComplexMatrixMeshJointLaw
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {D : Type*} [Fintype D] (k : ℕ)
    (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a b : (n : ℕ)→D→Fin (l n+2)) (hab : ∀ n j,(a n j).val≤(b n j).val)
    (w : X→D→Matrix U[k] U[k] ℝ) (hw : Continuous w) (a₀ b₀ : D→unitInterval)
    (ha : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ a n) atTop (𝓝 a₀))
    (hb : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ b n) atTop (𝓝 b₀)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
      openBulkPathFromEndpoint
    let B (n : ℕ) (x : X) (i : Fin (l n+1)) := ∑ j,if (a n j).val ≤ i.val ∧ i.val < (b n j).val
      then w x j else 0
    let ν (n : ℕ) : ProbabilityMeasure E[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    Tendsto (fun n ↦ (ProbabilityMeasure.prod (μ n) (ν n)).map
      (fun p : X×E[k,l n] ↦ (p.1,crossoverGaussianBlockPrefixPath (B n p.1) p.2))) atTop
      (𝓝 ((μ₀.prod (ProbabilityMeasure.pi (fun _ : U[k] ↦ Q))).map
        (fun p ↦ (p.1,crossoverMatrixMeshPath a₀ b₀ (w p.1) p.2)))) := by
  intro t Q B ν
  let A := (D→unitInterval)×(D→unitInterval)
  let H := U[k]→P
  let g (n : ℕ) : A := (crossoverGridEndpoint (l n) ∘ a n,crossoverGridEndpoint (l n) ∘ b n)
  let R (n : ℕ) := crossoverCyclicComplexDriverPathLaw k (l n) (q n) (W n)
  let R₀ := ProbabilityMeasure.pi (fun _ : U[k] ↦ Q)
  let F (p : A×(X×H)) : X×V[k] :=
    (p.2.1,crossoverMatrixMeshPath p.1.1 p.1.2 (w p.2.1) p.2.2)
  have hF : Continuous F := by
    have hArg : Continuous (fun p : A×(X×H) ↦ ((p.1.1,p.1.2,w p.2.1),p.2.2)) :=
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (hw.comp continuous_snd.fst))).prodMk continuous_snd.snd
    exact continuous_snd.fst.prodMk (continuous_crossoverMatrixMeshPath.comp hArg)
  have hR : Tendsto R atTop (𝓝 R₀) :=
    tendsto_crossoverCyclicComplexDriverPathLaw k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  have hP : Tendsto (fun n ↦ (μ n).prod (R n)) atTop (𝓝 (μ₀.prod R₀)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hR)
  have hT := (continuous_probabilityMeasure_map_of_joint_continuous hF).continuousAt.tendsto.comp
    ((ha.prodMk_nhds hb).prodMk_nhds hP)
  refine hT.congr (fun n ↦ ?_)
  let Aₙ := fun p : X×H ↦ F (g n,p)
  let Rₙ := crossoverCyclicComplexDriverPaths (k:=k) (n:=l n)
  have hAₙ : Measurable Aₙ := (hF.comp (continuous_const.prodMk continuous_id)).measurable
  have hRₙ : Measurable Rₙ := (continuous_crossoverCyclicComplexDriverPaths k (l n)).measurable
  have hMap : R n=(ν n).map Rₙ := rfl
  have hId : (μ n).map (id:X→X)=μ n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
  change ((μ n).prod (R n)).map Aₙ=_
  have hProd : (μ n).prod (R n)=((μ n).prod (ν n)).map (Prod.map id Rₙ) := calc
    _ = ((μ n).map id).prod ((ν n).map Rₙ) := by rw [hId,hMap]
    _ = _ := ProbabilityMeasure.map_prod_map (μ n) (ν n) measurable_id hRₙ
  rw [hProd]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hAₙ (measurable_id.prodMap hRₙ)]
  congr 1
  funext p
  exact Prod.ext rfl
    (crossoverGaussianBlockPrefixPath_eq_crossoverMatrixMeshPath (l n) (a n) (b n) (hab n) (w p.1) p.2).symm

end NHBandPoisson
