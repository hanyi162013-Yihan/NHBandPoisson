module

public import NHBandPoisson.CrossoverFrameWickGaussianLimit
public import NHBandPoisson.CrossoverNormalizedCubicWickReplacement

/-! The Gaussian limit of the Wick statistic transfers to the
unrestricted readout of the original recursive driver law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal ProbabilityTheory

namespace NHBandPoisson

local notation "C[" k "]" => GinibreHermitianComponent (k+1)
local notation "A[" k "]" => Fin 2 × C[k]
local notation "F[" k "," L "]" => Fin L → HermitianMatrixCoordinates (k+1)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n (k+1)

theorem measurable_crossoverFrameCubicWickScore {k L : ℕ} (q : ℝ) (v : Fin 2 → Fin 2 → ℝ) :
    Measurable (crossoverFrameCubicWickScore (k := k) (L := L) q v) := by
  have hY (i : Fin L) (a : A[k]) : Measurable (fun y : F[k,L] ↦ crossoverCubicLocalComponent y i a) :=
    (measurable_crossoverFrameComplexComponent a.2).comp
      (measurable_pi_apply (crossoverFrameAdjacentSitePerm L a.1 i))
  unfold crossoverFrameCubicWickScore
  apply Finset.measurable_fun_sum
  intro b _
  split_ifs
  · apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro i _
    unfold crossoverCubicWickMonomial
    fun_prop (disch := exact hY _ _)
  · exact measurable_const

def crossoverDriverCubicWickStatistic {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (q s : ℝ) (p : P[n,k]) : ℝ :=
  (Real.sqrt (n+1 : ℕ))⁻¹ *
    (crossoverFrameCubicWickScore q (crossoverCubicAdjacentCovariance q (n+1))
      (crossoverStandardizedFreeDriverFrame K s p)).re

theorem measurable_crossoverDriverCubicWickStatistic {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (q s : ℝ) :
    Measurable (crossoverDriverCubicWickStatistic (k := k) K q s) :=
  (Complex.continuous_re.measurable.comp ((measurable_crossoverFrameCubicWickScore q _).comp
    (measurable_crossoverStandardizedFreeDriverFrame K s))).const_mul _

theorem map_crossoverDriverCubicWickStatistic_eq {k n : ℕ} {q δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ) (hW : 0 < W) (hn : 1 ≤ n) :
    (crossoverHierarchicalFrameDriverLaw n q W (k+1)).map
      (crossoverDriverCubicWickStatistic (ginibreCyclicComplexRowCovariance n q W) q (Real.sqrt W)) =
    (Measure.pi (fun _ : Fin (n+1) × C[k] ↦ gaussianReal 0 1)).map
      (crossoverNormalizedFrameWickSum q (crossoverScalarARWeight q (n+1)) (n+1)) := by
  let L := n+1
  let K := ginibreCyclicComplexRowCovariance n q W
  let R := crossoverStandardizedFreeDriverFrame (k := k) K (Real.sqrt W)
  let y := crossoverFilteredFrameField (k := k) (L := L) (Finset.range L) (crossoverScalarARWeight q L)
  let f (x : F[k,L]) := (Real.sqrt L)⁻¹ * (crossoverFrameCubicWickScore q (crossoverCubicAdjacentCovariance q L) x).re
  let μ := crossoverHierarchicalFrameDriverLaw n q W (k+1)
  let ν := Measure.pi (fun _ : Fin L × C[k] ↦ gaussianReal 0 1)
  have hf : Measurable f := (Complex.continuous_re.measurable.comp (measurable_crossoverFrameCubicWickScore q _)).const_mul _
  have hy : Measurable y := (measurable_crossoverFrameFromGaussianComponents (k+1) L).comp
    (measurable_crossoverFilteredCoordinateFamily (Finset.range L) (crossoverScalarARWeight q L))
  have hR : Measurable R := measurable_crossoverStandardizedFreeDriverFrame K _
  have hM : μ.map R = ν.map y := map_crossoverStandardizedFreeDriverFrame_eq_fullFilter hq hδ hδ' hBulk hW hn
  change μ.map (f ∘ R) = _
  rw [← Measure.map_map hf hR, hM, Measure.map_map hf hy]
  congr 1
  funext x
  change (Real.sqrt L)⁻¹ * (crossoverFrameCubicWickScore q (crossoverCubicAdjacentCovariance q L) (y x)).re = _
  rw [re_crossoverFrameCubicWickScore_eq_innovation_sum hq hδ hδ' hBulk hn]
  rfl

set_option maxHeartbeats 7500000 in
theorem exists_tendstoInDistribution_crossoverDriverCubicWickStatistic (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ n, 0 ≤ q n ∧ q n ≤ 1 - δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (hn : ∀ n, 1 ≤ l n) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let μ n := crossoverHierarchicalFrameDriverLaw (l n) (q n) (W n) (k+1)
    let _ (n : ℕ) : IsProbabilityMeasure (μ n) := isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw
      (l n) (q n) (W n) (k+1)
    ∃ σ : ℝ≥0, TendstoInDistribution
      (fun n ↦ crossoverDriverCubicWickStatistic (K n) (q n) (Real.sqrt (W n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 σ) := by
  intro K μ hμ
  let L (n : ℕ) := l n+1
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  obtain ⟨σ, h⟩ := exists_tendstoInDistribution_crossoverNormalizedFrameWickSum k hδ hδ' h₀ h₀'
    q hq (Eventually.of_forall hBulk) L hL
  refine ⟨σ, ⟨(fun _ ↦ (measurable_crossoverDriverCubicWickStatistic _ _ _).aemeasurable),
    measurable_id.aemeasurable, ?_⟩⟩
  refine h.tendsto.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact (map_crossoverDriverCubicWickStatistic_eq (hBulk n).1 hδ hδ' (hBulk n).2 (hW n) (hn n)).symm

end NHBandPoisson
