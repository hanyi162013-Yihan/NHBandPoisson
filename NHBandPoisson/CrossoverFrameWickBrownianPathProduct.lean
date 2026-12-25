module

public import NHBandPoisson.CrossoverChannelIidOpenPathLimit
public import NHBandPoisson.CrossoverFrameWickBrownianGridProduct
public import NHBandPoisson.MarkedDyadicPathWeakLimit
public import NHBandPoisson.CrossoverPositiveFrameWickVariance

/-! The Wick score has a Gaussian limit independent of the full vector
of Brownian innovation paths in the uniform topology. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "P[" k "]" => K[k] → C(unitInterval,ℝ)
local notation "G[" k "," m "]" => Fin (2^m+1) → K[k] → ℝ

set_option maxHeartbeats 9500000 in
theorem exists_tendsto_crossoverFrameWick_brownianOpenPath_productLaw_with_variance (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L n := l n + 1
    let μ n := crossoverChannelGaussianProbability K[k] (L n)
    let X n := crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n)
      (crossoverScalarARWeight (q n) (L n)) (L n)
    let Y n := crossoverChannelIidOpenPath (I := K[k]) (l n)
    ∃ σ : ℝ≥0, (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧
      Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x, Y n x))) atTop
      (𝓝 ((zeroMeanGaussianLaw σ).prod (crossoverUnitBrownianOpenPathProductLaw K[k]))) := by
  intro L μ X Y
  classical
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  obtain ⟨σ,hX,hMoment⟩ := exists_gaussianLimit_and_secondMoment_crossoverNormalizedFrameWickSum
    k hδ hδ' h₀ h₀' q hq hBulk L hL
  have hVariance : (σ:ℝ)=crossoverPositiveWickVariance k q₀ := tendsto_nhds_unique hMoment
    (tendsto_integral_sq_crossoverNormalizedFrameWickSum k hδ hδ' h₀ h₀' q hq hBulk L hL)
  let G := zeroMeanGaussianLaw σ
  have hXlim : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 G) := by
    have h := hX.tendsto
    simp only [Measure.map_id] at h
    exact h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective rfl
  have hXm (n : ℕ) : Measurable (X n) := by
    let B := crossoverCubicWickTerms k (Finset.range (L n))
    have he : crossoverNormalizedChannelWickSumOn (L := L n) B crossoverCubicWickLag crossoverCubicWickLabel
        (crossoverCubicWickCoefficient (q n) (crossoverScalarARWeight (q n) (L n))) Finset.univ = X n :=
      funext (crossoverNormalizedChannelWickSumOn_frame _ _ _ _)
    rw [← he]
    exact measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  let B := crossoverUnitBrownianOpenPathProductLaw K[k]
  let Q := G.prod B
  let F (n : ℕ) (x : Fin (L n) × K[k] → ℝ) := (X n x,Y n x)
  let P n := (μ n).map (F n)
  have hF (n : ℕ) : Measurable (F n) :=
    (hXm n).prodMk (continuous_crossoverChannelIidOpenPath (l n)).measurable
  let E (d : ℕ) := crossoverOpenPathGridEval (I := K[k]) (unitDyadicGrid d)
  let J (d : ℕ) (v : G[k,d]) (a : K[k]) := unitDyadicGridInterpolateCLM d (fun j ↦ v j a)
  have hE (d : ℕ) : Continuous (E d) := continuous_crossoverOpenPathGridEval _
  have hJ (d : ℕ) : Continuous (J d) := continuous_pi fun a ↦
    (unitDyadicGridInterpolateCLM d).continuous.comp (continuous_pi fun j ↦
      (continuous_apply a).comp (continuous_apply j))
  have hClose (f : P[k]) : Tendsto (fun d ↦ J d (E d f)) atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_unitDyadicGridInterpolateCLM_eval (f a)
  refine ⟨σ,hVariance,tendsto_markedPathLaw_of_marginals_and_readouts P Q E J hE hJ hClose ?_ ?_ ?_⟩
  · change Tendsto _ atTop (𝓝 ((G.prod B).map Prod.fst))
    rw [ProbabilityMeasure.map_fst_prod]
    refine hXlim.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map measurable_fst (hF n)).symm
  · change Tendsto _ atTop (𝓝 ((G.prod B).map Prod.snd))
    rw [ProbabilityMeasure.map_snd_prod]
    refine (tendsto_crossoverChannelIidOpenPathLaw K[k] l hl).congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map measurable_snd (hF n)).symm
  · intro d
    let t := unitDyadicGrid d
    have ht : StrictMono t := by
      intro i j hij
      change ((i.val:ℝ)/(2:ℝ)^d) < ((j.val:ℝ)/(2:ℝ)^d)
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
    let D := crossoverUnitBrownianOpenGridProductLaw K[k] t
    let Z (n : ℕ) (x : Fin (L n) × K[k] → ℝ) := (X n x, crossoverChannelIidOpenGrid (l n) t x)
    have hZ (n : ℕ) : Measurable (Z n) :=
      (hXm n).prodMk (measurable_crossoverChannelIidOpenGrid _ _)
    obtain ⟨s, hs⟩ := exists_tendsto_crossoverFrameWick_brownianOpenGrid_productLaw k t ht
      (unitDyadicGrid_zero d) (unitDyadicGrid_last d) hδ hδ' h₀ h₀' q hq hBulk l hl
    have hs' : Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 ((zeroMeanGaussianLaw s).prod D)) := hs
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
      exact congrArg (G.prod) (map_crossoverUnitBrownianOpenPathProductLaw_grid K[k] t)
    rw [hG] at hs'
    rw [hQ]
    refine hs'.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (measurable_id.prodMap (hE d).measurable) (hF n)).symm

theorem exists_tendsto_crossoverFrameWick_brownianOpenPath_productLaw (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L n := l n + 1
    let μ n := crossoverChannelGaussianProbability K[k] (L n)
    let X n := crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n)
      (crossoverScalarARWeight (q n) (L n)) (L n)
    let Y n := crossoverChannelIidOpenPath (I := K[k]) (l n)
    ∃ σ : ℝ≥0, Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x, Y n x))) atTop
      (𝓝 ((zeroMeanGaussianLaw σ).prod (crossoverUnitBrownianOpenPathProductLaw K[k]))) := by
  intro L μ X Y
  obtain ⟨σ,_,h⟩ := exists_tendsto_crossoverFrameWick_brownianOpenPath_productLaw_with_variance k hδ hδ' h₀ h₀' q hq hBulk l hl
  exact ⟨σ,h⟩

end NHBandPoisson
