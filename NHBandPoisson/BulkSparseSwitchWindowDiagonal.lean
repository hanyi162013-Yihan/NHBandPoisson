module

public import NHBandPoisson.BulkSparseSwitchWindowLaw
public import NHBandPoisson.BulkGrowingSwitchCountFamily
public import NHBandPoisson.FullSequenceLabelCoupling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A slow deterministic diagonal transfers pooled Poisson window laws
to a growing collection of matrix windows on a shrinking physical region. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

set_option synthInstance.maxSize 1024

def sparseSwitchWindowExtent {I : Type*} [Fintype I] (a r : I → ℝ) : ℝ :=
  ∑ i, (|a i|+r i)

theorem abs_sparseSwitchEndpoint_le_extent {I : Type*} [Fintype I] (a r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (i : I) {t : ℝ} (ht : t ∈ Icc (a i) (a i+r i)) :
    |t| ≤ sparseSwitchWindowExtent a r := by
  have hLe : |t| ≤ |a i|+r i := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (a i),hr i,ht.1]
    · linarith [le_abs_self (a i),ht.2]
  exact hLe.trans (Finset.single_le_sum (f := fun j ↦ |a j|+r j)
    (fun j _ ↦ add_nonneg (abs_nonneg _) (hr j)) (Finset.mem_univ i))

set_option maxHeartbeats 23000000 in
theorem exists_tendsto_bandJointSparseSwitchProbability
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n))
    {I : ℕ → Type*} [∀ k,Fintype (I k)] (a r : ∀ k,I k → ℝ) (hr : ∀ k i, 0 < r k i)
    (Q : ProbabilityMeasure (FiniteBorelObservation SegmentSwitchMark))
    (hPoisson : Tendsto (fun k ↦ poissonSparseSwitchProbability (a k) (r k)) atTop (𝓝 Q)) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ sparseSwitchWindowExtent (a (k n)) (r (k n))/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointSparseSwitchProbability (W := W n) (L := L n) (s n) (z n)
        (a (k n)) (r (k n))) atTop (𝓝 (diagonalSparseSwitchProbability Q)) := by
  intro s
  let Y := ProbabilityMeasure (Bool → FiniteBorelObservation SegmentSwitchMark)
  let : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric Y
  let F k n : Y := bandJointSparseSwitchProbability (W := W n) (L := L n) (s n) (z n) (a k) (r k)
  let G k : Y := diagonalSparseSwitchProbability (poissonSparseSwitchProbability (a k) (r k))
  let E k := sparseSwitchWindowExtent (a k) (r k)
  let η (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hη k : 0 < η k := by unfold η; positivity
  have hη₀ : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hE k : 0 ≤ E k := Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (hr k i).le
  have hS := tendsto_bulkMeanUnfoldingScale_atTop W L z hN hDensity
  let T k n := dist (G k) (F k n) < η k ∧ E k/s n < η k
  have hT k : ∀ᶠ n in atTop, T k n := by
    have hF : Tendsto (F k) atTop (𝓝 (G k)) :=
      tendsto_bandJointSparseSwitchProbability hOrder hδ hδ' W L hW hL hN hScale z hz (a k) (r k) (hr k)
    have hPhysical : Tendsto (fun n ↦ E k/s n) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp hS).const_mul (E k)
    filter_upwards [Metric.tendsto_nhds.mp hF (η k) (hη k),
      hPhysical (Iio_mem_nhds (hη k))] with n hNear hSmall
    exact ⟨by simpa only [dist_comm] using hNear,hSmall⟩
  obtain ⟨k,hk,hStage⟩ := exists_tendsto_diagonal hT
  have hε := hη₀.comp hk
  refine ⟨k,hk,?_,?_⟩
  · exact squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hE _) (Real.sqrt_nonneg _))
      (hStage.mono fun _ h ↦ h.2.le) hε
  · have hG : Tendsto (fun n ↦ G (k n)) atTop (𝓝 (diagonalSparseSwitchProbability Q)) :=
      continuous_diagonalSparseSwitchProbability.continuousAt.tendsto.comp (hPoisson.comp hk)
    change Tendsto (fun n ↦ F (k n) n) atTop _
    exact hG.congr_dist (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hStage.mono fun _ h ↦ h.1.le) hε)

end NHBandPoisson
