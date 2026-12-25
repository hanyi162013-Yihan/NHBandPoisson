module

public import NHBandPoisson.CrossoverChannelIidOpenPathLimit
public import NHBandPoisson.CrossoverCompactWickOpenGridProduct
public import NHBandPoisson.CrossoverChannelIidBrownianGridLaw
public import NHBandPoisson.MarkedDyadicPathWeakLimit

/-! The compact Gaussian Wick score has a Gaussian limit independent of the full vector
of Brownian innovation paths in the uniform topology. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ}
local notation "P" => (I → C(unitInterval,ℝ))
local notation "Grid[" m "]" => (Fin (2^m+1) → I → ℝ)

set_option maxHeartbeats 9500000 in
theorem exists_tendsto_crossoverCompactWick_brownianOpenPath_productLaw (H : I→Matrix (Fin k) (Fin k) ℂ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L n := l n + 1
    let μ n := crossoverChannelGaussianProbability I (L n)
    let X n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let Y n := crossoverChannelIidOpenPath (I := I) (l n)
    ∃ σ : ℝ≥0, Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x, Y n x))) atTop
      (𝓝 ((zeroMeanGaussianLaw σ).prod (crossoverUnitBrownianOpenPathProductLaw I))) := by
  intro L μ X Y
  classical
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  obtain ⟨σ, hX⟩ := exists_tendstoInDistribution_crossoverCompactWickScore
    H hδ hδ' h₀ h₀' q hq hBulk L hL
  let G := zeroMeanGaussianLaw σ
  have hXlim : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 G) := by
    have h := hX.tendsto
    simp only [Measure.map_id] at h
    exact h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective rfl
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  let B := crossoverUnitBrownianOpenPathProductLaw I
  let Q := G.prod B
  let F (n : ℕ) (x : Fin (L n) × I → ℝ) := (X n x,Y n x)
  let laws n := (μ n).map (F n)
  have hF (n : ℕ) : Measurable (F n) :=
    (hXm n).prodMk (continuous_crossoverChannelIidOpenPath (l n)).measurable
  let E (d : ℕ) := crossoverOpenPathGridEval (I := I) (unitDyadicGrid d)
  let J (d : ℕ) (v : Grid[d]) (a : I) := unitDyadicGridInterpolateCLM d (fun j ↦ v j a)
  have hE (d : ℕ) : Continuous (E d) := continuous_crossoverOpenPathGridEval _
  have hJ (d : ℕ) : Continuous (J d) := continuous_pi fun a ↦
    (unitDyadicGridInterpolateCLM d).continuous.comp (continuous_pi fun j ↦
      (continuous_apply a).comp (continuous_apply j))
  have hClose (f : P) : Tendsto (fun d ↦ J d (E d f)) atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_unitDyadicGridInterpolateCLM_eval (f a)
  refine ⟨σ, tendsto_markedPathLaw_of_marginals_and_readouts laws Q E J hE hJ hClose ?_ ?_ ?_⟩
  · change Tendsto _ atTop (𝓝 ((G.prod B).map Prod.fst))
    rw [ProbabilityMeasure.map_fst_prod]
    refine hXlim.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map measurable_fst (hF n)).symm
  · change Tendsto _ atTop (𝓝 ((G.prod B).map Prod.snd))
    rw [ProbabilityMeasure.map_snd_prod]
    refine (tendsto_crossoverChannelIidOpenPathLaw I l hl).congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map measurable_snd (hF n)).symm
  · intro d
    let t := unitDyadicGrid d
    have ht : StrictMono t := by
      intro i j hij
      change ((i.val:ℝ)/(2:ℝ)^d) < ((j.val:ℝ)/(2:ℝ)^d)
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
    let D := crossoverUnitBrownianOpenGridProductLaw I t
    let Z (n : ℕ) (x : Fin (L n) × I → ℝ) := (X n x, crossoverChannelIidOpenGrid (l n) t x)
    have hZ (n : ℕ) : Measurable (Z n) :=
      (hXm n).prodMk (measurable_crossoverChannelIidOpenGrid _ _)
    obtain ⟨s,D₀,hs,hD⟩ := exists_tendsto_crossoverCompactWick_iidOpenGrid_productLaw H t ht
      (unitDyadicGrid_zero d) (unitDyadicGrid_last d) hδ hδ' h₀ h₀' q hq hBulk l hl
    have hD₀ : D₀=D := tendsto_nhds_unique hD (tendsto_crossoverChannelIidOpenGridLaw I t l hl)
    have hs' : Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 ((zeroMeanGaussianLaw s).prod D)) :=
      hD₀ ▸ hs
    have hG : zeroMeanGaussianLaw s = G := by
      have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hs' continuous_fst
      rw [ProbabilityMeasure.map_fst_prod] at h
      apply tendsto_nhds_unique _ hXlim
      refine h.congr fun n ↦ ?_
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map measurable_fst (hZ n)
    have hId : G.map id = G := ProbabilityMeasure.toMeasure_injective Measure.map_id
    have hQ : Q.map (Prod.map id (E d)) = G.prod D := by
      change (G.prod B).map (Prod.map id (E d)) = _
      rw [← ProbabilityMeasure.map_prod_map G B measurable_id (hE d).measurable, hId]
      exact congrArg (G.prod) (map_crossoverUnitBrownianOpenPathProductLaw_grid I t)
    rw [hG] at hs'
    rw [hQ]
    refine hs'.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (measurable_id.prodMap (hE d).measurable) (hF n)).symm

end NHBandPoisson
