module

public import ExpandedPartitionPoisson
public import ExpandedBorelTransport
public import NHBandPoisson.ExpandedCountProjectionLaw
public import NHBandPoisson.ExpandedPoissonSiteLift
public import NHBandPoisson.PoissonCountVariation

/-! Section 7.3. The direct partition proof extends to joint counts in all
bounded Borel windows. Counts of overlapping windows are read as sums of
independent Poisson counts on the regions of constant membership. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

open PlanarPoissonSample

variable {I : Type} [Fintype I] {δ : ℝ}

/-- The count conclusion of Theorem 1.3 for disjoint bounded Borel windows
up to null sets, with no condition on the boundaries. -/
theorem expanded_partition_disjoint_counts (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ bulk δ)
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hDis : ∀ i j, i ≠ j → volume (B i ∩ B j) = 0) :
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal))) atTop (𝓝 0) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))))
        atTop (𝓝 0)) := by
  obtain ⟨hOne,hPi⟩ := ((expanded_partition_theorem1_3 hδ hδ' hW hL h).2 z hz).1
  obtain ⟨P,hP⟩ := exists_expandedPartition hW hL h
  have hm {U : Set ℂ} (hu : MeasurableSet U) (hb' : Bornology.IsBounded U) :=
    expanded_partition_count_means hδ hδ' P hW hL hz (tendsto_poissonAspectRoot hW hL h) hP hu hb'
  constructor
  · let p : Ioi (0:ℝ) := ⟨1,zero_lt_one⟩
    have hp : proportionalPlanarPoissonLaw p = unitPlanarPoissonLaw := by
      rw [proportionalPlanarPoissonLaw,show inverseSqrtScale p=⟨1,zero_lt_one⟩ by
        ext; simp [p,inverseSqrtScale],dilatedPlanarLaw_one]
    rw [← hp] at hOne
    simpa only [p,Real.toNNReal_one,one_mul] using
      scaledBand_poissonCountWasserstein_borel (W:=W) (L:=L) (poissonCutScale W L z)
        z p hOne hB hb hDis (fun U hu hb' ↦ by simpa only [p,mul_one] using (hm hu hb').1)
  · intro hg
    exact scaledBand_poissonCountWasserstein_borel (W:=W) (L:=L)
      (fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)) z ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩
      (hPi hg) hB hb hDis (fun U hu hb' ↦ (hm hu hb').2 hg)

/-- A single Poisson process gives the joint law, with dependence computed
from the areas of the disjoint membership regions. -/
theorem expanded_partition_borel_counts (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ bulk δ)
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i)) :
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B)
      (expandedPoissonRegionLaw 1 B)) atTop (𝓝 0) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B)
      (expandedPoissonRegionLaw Real.pi⁻¹ B)) atTop (𝓝 0)) := by
  let C (J : WindowMembershipPatterns I) := windowMembershipRegion B J.val
  have hc (J : WindowMembershipPatterns I) : MeasurableSet (C J) :=
    measurableSet_windowMembershipRegion hB _
  have hb' (J : WindowMembershipPatterns I) : Bornology.IsBounded (C J) :=
    isBounded_windowMembershipRegion hb J
  have hd (J K : WindowMembershipPatterns I) (hJK : J ≠ K) : volume (C J ∩ C K) = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_windowMembershipRegion B hJK),
      measure_empty]
  have hh := expanded_partition_disjoint_counts hδ hδ' hW hL h hz hc hb' hd
  constructor
  · unfold expandedPoissonRegionLaw
    simp only [Real.toNNReal_one, one_mul]
    exact tendsto_countWassersteinOne_scaled_membership (fun n ↦ matrixLaw (W n) (L n))
      (poissonCutScale W L z) z hB hh.1
  · intro hg
    exact tendsto_countWassersteinOne_scaled_membership (fun n ↦ matrixLaw (W n) (L n))
      (fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)) z hB (hh.2 hg)

end NHBandPoisson

