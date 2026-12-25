module

public import NHBandPoisson.CrossoverContinuousShearLimit
public import NHBandPoisson.CrossoverShearFiberLaws
public import NHBandPoisson.ProbabilityMeasureMapFamily
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The free row has a canonical limiting law for every continuous
weight path. Both the lattice sequence and the Brownian mesh sequence
determine the same limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×U[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])
local notation "H[" k "]" => (U[k]→C(unitInterval,ℝ))

private theorem probabilityMeasure_map_snd_of_dirac_prod {X Z V : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace V]
    (x : X) (ν : ProbabilityMeasure Z) (g : X×Z→V) (hg : Measurable g) :
    (((diracProba x).prod ν).map (fun p ↦ (p.1,g p))).map Prod.snd =
      ν.map (fun z ↦ g (x,z)) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hg)]
  change ((Measure.dirac x).prod (ν:Measure Z)).map (Prod.snd ∘ (fun p ↦ (p.1,g p)))=_
  have hmk : Measurable (Prod.mk x : Z→X×Z) := measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod,Measure.map_map (measurable_snd.comp (measurable_fst.prodMk hg)) hmk]
  rfl

private theorem continuous_of_cofinal_sequential_limit {X Y : Type*}
    [MetricSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (A : ℕ→X→Y) (B : X→Y)
    (H : ∀ ψ : ℕ→ℕ,Tendsto ψ atTop atTop →
      ∀ {x : ℕ→X} {x₀ : X},Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n ↦ A (ψ n) (x n)) atTop (𝓝 (B x₀))) :
    Continuous B := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  apply continuous_iff_seqContinuous.mpr
  intro x x₀ hx
  have hSelect (n : ℕ) : ∃ m≥n,dist (A m (x n)) (B (x n)) < 1/(n+1:ℝ) := by
    have h := H id tendsto_id (tendsto_const_nhds (x:=x n))
    exact ((eventually_ge_atTop n).and (Metric.tendsto_nhds.mp h _ (by positivity))).exists
  choose ψ hψ₁ hψ₂ using hSelect
  have hψ : Tendsto ψ atTop atTop := tendsto_atTop.mpr fun n ↦
    (eventually_ge_atTop n).mono fun m hm ↦ hm.trans (hψ₁ m)
  have hA := H ψ hψ hx
  have hDist : Tendsto (fun n ↦ dist (A (ψ n) (x n)) (B (x n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hψ₂ n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hSum : Tendsto (fun n ↦ dist (A (ψ n) (x n)) (B (x n))+
      dist (A (ψ n) (x n)) (B x₀)) atTop (𝓝 0) := by
    simpa only [zero_add] using (hDist.add ((tendsto_iff_dist_tendsto_zero).mp hA))
  apply (tendsto_iff_dist_tendsto_zero).mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hSum
  change dist (B (x n)) (B x₀)≤dist (A (ψ n) (x n)) (B (x n))+dist (A (ψ n) (x n)) (B x₀)
  simpa only [dist_comm (B (x n)) (A (ψ n) (x n))] using
    dist_triangle (B (x n)) (A (ψ n) (x n)) (B x₀)

attribute [local irreducible] crossoverMatrixMeshPath crossoverGaussianBlockPrefixPath
  crossoverBrownianBridgePathLaw crossoverGaussianEndpointLaw openBulkPathFromEndpoint

private theorem continuous_crossoverShearFiberReadout
    {X : Type} [TopologicalSpace X] {k l : ℕ}
    {w : X×unitInterval→M[k]} (hw : Continuous w) :
    Continuous (fun p : X×D[k,l] ↦ crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint l i.castSucc))ᴴ) p.2) := by
  have hArg : Continuous (fun p : X×D[k,l] ↦
      ((fun i : Fin (l+1) ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint l i.castSucc))ᴴ),p.2)) := by
    refine (continuous_pi fun i ↦ ?_).prodMk continuous_snd
    exact continuous_gaussianComplexMatrixRealification.comp
      (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const)))
  exact continuous_crossoverGaussianBlockPrefixPath_joint.comp hArg

set_option maxHeartbeats 4500000 in
theorem exists_crossoverCyclicComplexShear_fiber_limit
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    ∃ P₀ : X→ProbabilityMeasure V[k],Continuous P₀ ∧
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u)))
        atTop (𝓝 (P₀ x))) ∧
      (∀ ψ : ℕ→ℕ,Tendsto ψ atTop atTop →
        ∀ {x : ℕ→X} {x₀ : X},Tendsto x atTop (𝓝 x₀) →
          Tendsto (fun n ↦ crossoverCyclicComplexShearFiberLaw k (l (ψ n)) (q (ψ n)) (W (ψ n))
            (fun u ↦ w (x n,u))) atTop (𝓝 (P₀ x₀))) := by
  intro t
  let Q := ProbabilityMeasure.pi (fun _ : U[k] ↦ crossoverBrownianFreeDriverLaw t)
  let A (m : ℕ) (x : X) := crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u))
  let B (n : ℕ) (x : X) := crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u))
  have hCommon (ψ : ℕ→ℕ) (hψ : Tendsto ψ atTop atTop) {x : ℕ→X} {x₀ : X}
      (hx : Tendsto x atTop (𝓝 x₀)) :
      ∃ P : ProbabilityMeasure V[k],
        Tendsto (fun m ↦ A m x₀) atTop (𝓝 P) ∧
        Tendsto (fun n ↦ B (ψ n) (x n)) atTop (𝓝 P) := by
    let μ (n : ℕ) := diracProba (x n)
    let μ₀ := diracProba x₀
    have hμ : Tendsto μ atTop (𝓝 μ₀) := continuous_diracProba.continuousAt.tendsto.comp hx
    obtain ⟨G,hG,hF,hT⟩ := exists_tendsto_crossoverCyclicComplexContinuousShearLaw
      k μ hμ w hw (q ∘ ψ) hq₀ hq₀' hδ hδ' (fun n ↦ hq (ψ n)) (fun n ↦ hBulk (ψ n))
      (hQL.comp hψ) (l ∘ ψ) (hL.comp hψ) (W ∘ ψ) (fun n ↦ hW (ψ n)) hτ (hRatio.comp hψ)
    dsimp only at hF hT
    let P := (((diracProba x₀).prod Q).map G).map Prod.snd
    let F (m : ℕ) (p : X×H[k]) := (p.1,crossoverMatrixMeshPath
      (fun j : Fin (m+1) ↦ crossoverGridEndpoint m j.castSucc)
      (fun j ↦ crossoverGridEndpoint m j.succ)
      (fun j ↦ gaussianComplexMatrixRealification
        (w (p.1,crossoverGridEndpoint m j.castSucc))ᴴ) p.2)
    have hF' (m : ℕ) : Measurable (F m) := by
      apply measurable_fst.prodMk
      have hWght : Continuous (fun p : X×H[k] ↦ fun j : Fin (m+1) ↦
          gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint m j.castSucc))ᴴ) := by
        exact continuous_pi fun j ↦ continuous_gaussianComplexMatrixRealification.comp
          (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const)))
      exact (continuous_crossoverMatrixMeshPath.comp
        ((continuous_const.prodMk (continuous_const.prodMk hWght)).prodMk continuous_snd)).measurable
    have hMesh : Tendsto (fun m ↦ ((diracProba x₀).prod Q).map (F m)) atTop
        (𝓝 (((diracProba x₀).prod Q).map G)) :=
      (hF.tendstoInDistribution fun m ↦ (hF' m).aemeasurable).tendsto
    have hPush := ProbabilityMeasure.continuous_map
      (continuous_snd : Continuous (Prod.snd : X×V[k]→V[k]))
    refine ⟨P,(hPush.continuousAt.tendsto.comp hMesh).congr (fun m ↦ ?_),
      (hPush.continuousAt.tendsto.comp hT).congr (fun n ↦ ?_)⟩
    · exact probabilityMeasure_map_snd_of_dirac_prod x₀ Q _ (hF' m |> fun h ↦
        measurable_snd.comp h)
    · let ν : ProbabilityMeasure D[k,l (ψ n)] :=
        ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l (ψ n)) (q (ψ n)) (W (ψ n))),
          inferInstance⟩
      let g (p : X×D[k,l (ψ n)]) := crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l (ψ n)) i.castSucc))ᴴ) p.2
      have hg : Continuous g := continuous_crossoverShearFiberReadout hw
      change (((diracProba (x n)).prod ν).map (fun p ↦ (p.1,g p))).map Prod.snd =
        ν.map (fun z ↦ g (x n,z))
      exact probabilityMeasure_map_snd_of_dirac_prod (x n) ν g hg.measurable
  have hA (x₀ : X) : ∃ P : ProbabilityMeasure V[k],Tendsto (fun m ↦ A m x₀) atTop (𝓝 P) :=
    (hCommon id tendsto_id (tendsto_const_nhds (x:=x₀))).imp fun _ h ↦ h.1
  choose P₀ hP₀ using hA
  have hB (ψ : ℕ→ℕ) (hψ : Tendsto ψ atTop atTop) {x : ℕ→X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀)) :
      Tendsto (fun n ↦ B (ψ n) (x n)) atTop (𝓝 (P₀ x₀)) := by
    obtain ⟨P,hP,h⟩ := hCommon ψ hψ hx
    rwa [tendsto_nhds_unique hP (hP₀ x₀)] at h
  exact ⟨P₀,continuous_of_cofinal_sequential_limit B P₀ hB,hP₀,hB⟩

end NHBandPoisson
