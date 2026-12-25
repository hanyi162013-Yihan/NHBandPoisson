module

public import ExpandedPartitionSite

/-! Section 7.3 at the physical scale √N. A limit of the local densities
fixes the intensity, even along sequences with varying widths and centers.
Mean counts are obtained directly from the one-point estimates, including
windows whose boundaries have positive area. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

/-- Undo density unfolding at any strictly positive limiting density.
Only eventual positivity of the unfolding factors is necessary. -/
theorem tendsto_sqrtSizeSpectrum_of_positive_density_limit
    {α : Type*} {l : Filter α} {W L : α → ℕ}
    (μ : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : α → ℝ) (z : α → ℂ) (p : Ioi (0:ℝ)) (hν : Tendsto ν l (𝓝 (p:ℝ)))
    (hOwn : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν n)) (z n)) l (𝓝 unitPlanarPoissonLaw)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n)
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n)) l (𝓝 (proportionalPlanarPoissonLaw p)) := by
  have hp : 0 < (p:ℝ) := p.property
  let d (n : α) : Ioi (0:ℝ) := ⟨max (ν n) ((p:ℝ)/2), (half_pos hp).trans_le (le_max_right _ _)⟩
  have he : ∀ᶠ n in l, ν n = (d n:ℝ) := by
    filter_upwards [hν.eventually_const_lt (half_lt_self hp)] with n hn
    exact (max_eq_left hn.le).symm
  have hd : Tendsto d l (𝓝 p) := tendsto_subtype_rng.mpr (hν.congr' he)
  have hD := continuous_inverseSqrtScale.continuousAt.tendsto.comp hd
  refine (tendsto_dilatedPlanarLaw hD hOwn).congr' ?_
  filter_upwards [he] with n hn
  rw [dilatedPlanarLaw_scaledBandSpectralPointProcessLaw, hn]
  have hV : 0 < (d n:ℝ) := (d n).property
  change scaledBandSpectralPointProcessLaw (μ n)
    ((Real.sqrt (d n:ℝ))⁻¹ * Real.sqrt (((W n*L n:ℕ):ℝ)*(d n:ℝ))) (z n) = _
  rw [mul_comm (((W n*L n:ℕ):ℝ)), Real.sqrt_mul hV.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hV).ne', one_mul]

/-- The process and the bounded Borel means converge at the same
physical scale, throughout the full range of the partition proof. -/
theorem expanded_moving_process_means {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ bulk δ)
    (p : Ioi (0:ℝ)) (hp : Tendsto (fun n ↦ bulkMeanDensityLimit (W n) (z n)) atTop (𝓝 (p:ℝ))) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n)) atTop (𝓝 (proportionalPlanarPoissonLaw p)) ∧
    ∀ U : Set ℂ, MeasurableSet U → Bornology.IsBounded U →
      Tendsto (fun n ↦ ∫ A, (scaledBandWindowCount (Real.sqrt ((W n*L n:ℕ):ℝ))
        (z n) U A : ℝ) ∂matrixLaw (W n) (L n)) atTop (𝓝 (volume.real U * (p:ℝ))) := by
  constructor
  · exact tendsto_sqrtSizeSpectrum_of_positive_density_limit (fun n ↦ matrixLaw (W n) (L n))
      _ z p hp (((expanded_partition_theorem1_3 hδ hδ' hW hL h).2 z hz).1.1)
  obtain ⟨P,hP⟩ := exists_expandedPartition hW hL h
  have hb := tendsto_expandedPartitionBlocks_div hW (tendsto_poissonAspectRoot hW hL h)
  intro U hU hu
  obtain ⟨R,hR,hUR⟩ := hu.subset_ball_lt 0 (0:ℂ)
  have ht := hp.mul_const (volume.real U)
  rw [mul_comm (p:ℝ)] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv : 0 < volume.real U + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  let η := (ε/2)/(volume.real U+1)
  have hη : 0 < η := div_pos (half_pos hε) hv
  have hm := expanded_partition_density_counts_eventually (L:=L) hδ hδ' hR.le hη
    (Eventually.of_forall hW) hb
  filter_upwards [hP,hm,Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with n hn h₀ h₁
  refine (dist_triangle _ (bulkMeanDensityLimit (W n) (z n) * volume.real U) _).trans_lt ?_
  have h₂ := (h₀ (P n) hn.min _ (hz n) _ hU (hUR.trans ball_subset_closedBall)).1
  have h₃ : η * volume.real U ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
      (div_mul_cancel₀ _ hv.ne')
  rw [Real.dist_eq _ (bulkMeanDensityLimit _ _ * _)]
  exact (add_lt_add_of_le_of_lt (h₂.trans h₃) h₁).trans_eq (add_halves _)

end NHBandPoisson
