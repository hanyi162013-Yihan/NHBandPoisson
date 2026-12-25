module

public import ExpandedPartitionCounts
public import ExpandedPartitionLaplace

/-! Direct proof of Theorem 1.3 following the single partition of Section
7.3. All regimes use the same proof. The test function is nonnegative,
continuous and compactly supported. The centers need not converge. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

/-- Use a partition chosen solely from W and L for all centers, test
functions and compactly supported disk comparisons. -/
theorem expanded_partition_laplace_both {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} (hw : ∀ n, 1 ≤ W n) (hl : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    ∃ P : ∀ n, OpenPathPartition (L n),
      (∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n)) ∧
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ExpandedPartitionDiskDifference W L z P ∧
      ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ w,0 ≤ f w) →
        Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
          Real.exp (-(∑ j, f ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A j)))
          ∂matrixLaw (W n) (L n)) atTop (𝓝 (unitPlanarPoissonLaplace f)) ∧
        Tendsto (fun n ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) (z n) f)
          atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
  obtain ⟨P,hP⟩ := exists_expandedPartition hw hl h
  have ha := tendsto_poissonAspectRoot hw hl h
  refine ⟨P,hP,?_⟩
  intro z hz
  have hD : ExpandedPartitionDiskDifference W L z P :=
    expanded_partition_disk_comparison hδ hδ' P hw hl hz ha hP
  exact ⟨hD,fun f hf hc hp ↦ ⟨expanded_partition_laplace_Y hδ hδ' P hz hw hl ha hP f hf hc hp,
    expanded_partition_laplace_X hδ hδ' P hz hw hl ha hP hD f hf hc hp⟩⟩

/-- Uniformity follows by choosing a bad center along every failing
subsequence. There is no further splitting by width or aspect ratio. -/
theorem expanded_partition_uniform_laplace : PoissonFullRangeLaplace := by
  classical
  intro δ hδ hδ' W L hw hl h f hf hc hp
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hFail
  have hbad : ∃ᶠ n in atTop, ∃ z ∈ bulk δ,
      ε ≤ dist (unitPlanarPoissonLaplace f)
        (ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f) := by
    apply (not_eventually.mp hFail).mono
    intro n hn
    push Not at hn
    exact hn
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_forall_of_frequently hbad
  choose z hz hbad' using hφ'
  obtain ⟨P,_,H⟩ := expanded_partition_laplace_both hδ hδ' (W:=W ∘ φ) (L:=L ∘ φ)
    (fun i ↦ hw (φ i)) (fun i ↦ hl (φ i)) (h.comp hφ)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ((H z hz).2 f hf hc hp).2 ε hε).exists
  exact (hbad' i).not_gt (by rw [dist_comm]; exact hi)

/-- Theorem 1.3 from the direct single-partition proof. -/
theorem expanded_partition_theorem1_3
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
  exact expanded_partition_conclusions_of_laplace expanded_partition_uniform_laplace hδ hδ' hW hL h

end NHBandPoisson

