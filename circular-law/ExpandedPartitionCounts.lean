module

public import ExpandedPartitionMatching
public import PoissonExpandedCounts
public import NHBandPoisson.PoissonCountWasserstein

/-! Final step of Section 7.3. Use the convergence of the expectations
of the two kinds of counts and the Laplace limit to construct couplings
with arbitrarily small expected ℓ¹ cost. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

private theorem expanded_density_moving {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W : ℕ → ℕ} (hg : Tendsto W atTop atTop) {z : ℕ → ℂ} (hz : ∀ n,z n ∈ bulk δ) :
    Tendsto (fun n ↦ bulkMeanDensityLimit (W n) (z n)) atTop (𝓝 Real.pi⁻¹) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg.eventually
    (Metric.tendstoUniformlyOn_iff.mp (expandedBulkDensity_tendstoUniformlyOn hδ hδ') ε hε)]
      with n hn
  rw [dist_comm]
  exact hn _ (hz n)

theorem expanded_partition_count_means {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {B : Set ℂ} (hB : MeasurableSet B) (hB' : Bornology.IsBounded B) :
    Tendsto (fun n ↦ ∫ A, (scaledBandWindowCount (poissonCutScale W L z n) (z n) B A:ℝ)
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (volume.real B)) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ ∫ A, (scaledBandWindowCount
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B A:ℝ) ∂matrixLaw (W n) (L n))
        atTop (𝓝 (volume.real B * Real.pi⁻¹))) := by
  obtain ⟨K,hK,hBK⟩ := hB'.subset_ball_lt 0 (0:ℂ)
  have hsub := hBK.trans ball_subset_closedBall
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [expanded_partition_window_mean hδ hδ' P hW hL hz hb hP hK.le
      (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact (hn B hB hsub).1.trans_lt (half_lt_self hε)
  · intro hg
    have ht := (expanded_density_moving hδ hδ' hg hz).mul_const (volume.real B)
    rw [mul_comm Real.pi⁻¹] at ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hμ : 0 < volume.real B + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
    let η := (ε/2)/(volume.real B+1)
    have hη : 0 < η := div_pos (half_pos hε) hμ
    have hm := expanded_partition_density_counts_eventually (L:=L) hδ hδ' hK.le hη
      (Eventually.of_forall hW) (tendsto_expandedPartitionBlocks_div hW hb)
    filter_upwards [hP,hm,Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with n hn h h'
    refine (dist_triangle _ (bulkMeanDensityLimit (W n) (z n) * volume.real B) _).trans_lt ?_
    have h₁ := (h (P n) hn.min _ (hz n) _ hB hsub).1
    have h₂ : η * volume.real B ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
        (div_mul_cancel₀ _ hμ.ne')
    rw [Real.dist_eq _ (bulkMeanDensityLimit _ _ * _)]
    exact (add_lt_add_of_le_of_lt (h₁.trans h₂) h').trans_eq (add_halves _)

theorem expanded_partition_conclusions_of_laplace (hLap : PoissonFullRangeLaplace)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    (∀ f : ℂ→ℝ, Continuous f → HasCompactSupport f → (∀ w,0≤f w) →
      TendstoUniformlyOn (fun n z ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f)
        (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)) ∧
    ∀ z : ℕ→ℂ, (∀ n,z n∈bulk δ) →
    (Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw))) ∧
    ∀ {I : Type} [Fintype I], ∀ B : I → Set ℂ, (∀ i,MeasurableSet (B i)) →
    (∀ i,Bornology.IsBounded (B i)) → (∀ i,volume (frontier (B i))=0) →
    (∀ i j,i≠j → volume (B i ∩ B j)=0) →
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal))) atTop (𝓝 0) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))))
        atTop (𝓝 0)) := by
  refine ⟨hLap δ hδ hδ' W L hW hL h,?_⟩
  intro z hz
  have hOne := tendsto_unfoldedPoisson_fullRange hLap hδ hδ' hW hL hz h
  have hPi := fun hg : Tendsto W atTop atTop ↦
    tendsto_sqrtSizeSpectrum_of_density_limit (fun n ↦ matrixLaw (W n) (L n))
      _ z (expanded_density_moving hδ hδ' hg hz) hOne
  refine ⟨⟨hOne,hPi⟩,?_⟩
  intro I _ B hB hb hNull hDis
  obtain ⟨P,hP⟩ := exists_expandedPartition hW hL h
  have hm i := expanded_partition_count_means hδ hδ' P hW hL hz
    (tendsto_poissonAspectRoot hW hL h) hP (hB i) (hb i)
  constructor
  · let p : Ioi (0:ℝ) := ⟨1,zero_lt_one⟩
    have hp : proportionalPlanarPoissonLaw p = unitPlanarPoissonLaw := by
      rw [proportionalPlanarPoissonLaw,show inverseSqrtScale p=⟨1,zero_lt_one⟩ by
        ext; simp [p,inverseSqrtScale],dilatedPlanarLaw_one]
    rw [← hp] at hOne
    apply countWassersteinOne_tendsto
    intro ε hε
    simpa only [p,Real.toNNReal_one,one_mul] using
      eventually_exists_scaledBand_poissonCountCoupling (W:=W) (L:=L) (poissonCutScale W L z)
        z p hOne hB hb hNull hDis (fun i ↦ by simpa only [p,mul_one] using (hm i).1) hε
  · intro hg
    apply countWassersteinOne_tendsto
    intro ε hε
    exact eventually_exists_scaledBand_poissonCountCoupling (W:=W) (L:=L)
      (fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)) z ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩
      (hPi hg) hB hb hNull hDis (fun i ↦ (hm i).2 hg) hε

end NHBandPoisson

