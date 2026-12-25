module

public import NHBandPoisson.CrossoverWickBridgeFixedBlockLimit
public import NHBandPoisson.CrossoverIndependentGaussianBridgeLaw

/-! At fixed block size the retained cubic and the exact
independent Gaussian bridge evaluations converge to the
product of a centered Gaussian and Brownian bridge law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 2100000 in
theorem tendsto_crossoverRetainedWick_iidBridgeGrid_productLaw
    {r kept gap : ℕ} (hd : 0<kept+gap)
    (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ)
    (ha : ∀ b∈B, ∀ j, a b j≤gap) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let G := zeroMeanGaussianLaw (crossoverWickBlockVarianceRate (kept:=kept) (gap:=gap) B a c).toNNReal
    let Q := (crossoverBrownianBridgePathLaw 1).map (fun f j ↦ f (t j))
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map (fun x ↦
      (crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites (l n+1) kept gap) x,
        fun j ↦ ringIidGaussianPathSample (l n) x (t j)))) atTop (𝓝 (G.prod Q)) := by
  intro G Q
  let d := kept+gap
  let u (p : Fin kept × K) (j : Fin 3) := crossoverWickBlockOffset (gap:=gap) p.1 (a p.2 j)
  let ν := multivariateGaussian (0:EuclideanSpace ℝ (Fin 2))
    (crossoverWickBlockJointCovariance (Finset.univ ×ˢ B) u (fun p ↦ c p.2) (fun _ : Fin d ↦ 1))
  let μ' := Measure.pi (fun _ : Fin r ↦ ν)
  let w (i : Fin r) := Real.sqrt (((t i.succ:ℝ)-(t i.castSucc:ℝ))/(d:ℝ))
  let Z := crossoverWickIntervalProjection w (crossoverWickBridgeGridProjection t)
  let L n := l n+1
  let μ n := crossoverGaussianBlockProbability (L n)
  let X (n : ℕ) (x : Fin (L n) → ℝ) :=
    (crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites (L n) kept gap) x,
      fun j ↦ ringIidGaussianPathSample (l n) x (t j))
  have h := tendstoInDistribution_crossoverRetainedWick_with_iidBridgeGrid hd t ht h₀ h₁ B a c ha l hl
  have hZ : AEMeasurable Z μ' := h.aemeasurable_limit
  have hX (n : ℕ) : AEMeasurable (X n) (μ n : Measure (Fin (L n) → ℝ)) := h.forall_aemeasurable n
  let P : ProbabilityMeasure (ℝ × (Fin (r+1) → ℝ)) :=
    ⟨μ'.map Z,(Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩
  have hP : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 P) := by
    refine h.tendsto.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    rfl

  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hC := tendstoInDistribution_crossoverRetainedWickSum hd B a c ha
  have hC' : Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x).1)) atTop (𝓝 G) := by
    let P₁ (n : ℕ) : ProbabilityMeasure ℝ :=
      ⟨(crossoverGaussianBlockLaw (L n)).map (fun x ↦ (X n x).1),
        (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp_aemeasurable (hX n))).mpr inferInstance⟩
    have h' : Tendsto P₁ atTop (𝓝 G) := by
      have h' := hC.tendsto.comp hL
      simp only [Measure.map_id] at h'
      exact h' 
    refine h'.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have hQ : Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x).2)) atTop (𝓝 Q) :=
    tendsto_crossoverIidGaussianBridgeEvalLaw t l hl
  have hP₁ : Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x).1)) atTop (𝓝 (P.map Prod.fst)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_fst).congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hX n)
  have hP₂ : Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x).2)) atTop (𝓝 (P.map Prod.snd)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_snd).congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hX n)
  have h₁' : P.map Prod.fst=G := tendsto_nhds_unique hP₁ hC'
  have h₂' : P.map Prod.snd=Q := tendsto_nhds_unique hP₂ hQ
  have hInd : IndepFun (fun x ↦ (Z x).1) (fun x ↦ (Z x).2) μ' :=
    indepFun_crossoverWickIntervalLimit_projection (Finset.univ ×ˢ B) u (fun p ↦ c p.2)
      (fun _ : Fin d ↦ 1) w (crossoverWickBridgeGridProjection t)
  have hPQ : P=(P.map Prod.fst).prod (P.map Prod.snd) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map]
    change μ'.map Z = ((μ'.map Z).map Prod.fst).prod ((μ'.map Z).map Prod.snd)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZ,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hZ]
    exact hInd.map_prod_eq_prod_map_map (measurable_fst.comp_aemeasurable hZ)
      (measurable_snd.comp_aemeasurable hZ)
  rw [h₁',h₂'] at hPQ
  exact hPQ ▸ hP

end NHBandPoisson
