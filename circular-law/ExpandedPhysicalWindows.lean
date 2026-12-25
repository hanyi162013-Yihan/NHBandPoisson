module

public import ExpandedPhysicalWindowsDisk
public import NHBandPoisson.ConfigurationWindowCountComparison
public import NHBandPoisson.FiniteWindowMeanIntensity
public import NHBandPoisson.ExpandedCountCoupling

/-! Section 7.3. Direct coupling with the cut on the √N scale.
Fixed and varying bandwidths are covered by the same estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

/-- The open density bound passes to the limiting intensity uniformly
over all positive bandwidths. -/
theorem expandedBulkDensity_upper {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, bulkMeanDensityLimit W z ≤ C := by
  obtain ⟨C,hC,_,_,_,_,N,_,hOpen,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨M,hM⟩ := (expandedOpen_uniform_approximation hδ hδ' zero_lt_one).exists
  refine ⟨C+1,by positivity,?_⟩
  intro W hW z hz
  have hz' : z ∈ bulk (δ/2) := by
    change ‖z‖^2 ≤ 1-δ/2
    linarith [show ‖z‖^2 ≤ 1-δ from hz]
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hOpen W (M*W+N) hW (Nat.le_add_left _ _) z hz')
  rw [ENNReal.toReal_ofReal hC] at hd
  linarith [(abs_lt.mp (hM W (M*W+N) hW (Nat.le_add_right _ _) z hz)).1]

private theorem physical_disk_rescale {I : Type*} [Fintype I] (x : I → ℂ)
    {s t d : ℝ} (hd : 0 < d) (he : t = s*d) (u : ℂ) (r : ℝ) :
    configurationDiskCount (fun i ↦ (s:ℂ)*x i) u r =
      configurationDiskCount (fun i ↦ (t:ℂ)*x i) (d • u) (d*r) := by
  unfold configurationDiskCount
  apply Finset.sum_congr rfl
  intro i _
  have h : (t:ℂ)*x i - d • u = d • ((s:ℂ)*x i-u) := by
    rw [he, Complex.ofReal_mul, Complex.real_smul, Complex.real_smul]
    ring
  have hm : (t:ℂ)*x i ∈ ball (d • u) (d*r) ↔ (s:ℂ)*x i ∈ ball u r := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg hd.le,
      mul_lt_mul_iff_right₀ hd]
  by_cases hx : (s:ℂ)*x i ∈ ball u r
  · rw [indicator_of_mem hx, indicator_of_mem (hm.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]

/-- Moving the center and the radius by the factor √ν turns the physical
disk into an unfolded disk whose radius stays in a compact interval. -/
theorem expanded_physical_disk_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n)) :
    ∀ K > 0, ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ K →
      let s := Real.sqrt ((W n*L n:ℕ):ℝ)
      (∫ A : BandMatrix (W n) (L n), |configurationDiskCount
        (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z n)) u r -
        configurationDiskCount ((P n).unfoldedRingLeafEigenvalues s (z n) A) u r|
        ∂matrixLaw (W n) (L n)) ≤ ε := by
  intro K hK r hr ε hε
  obtain ⟨c,hc,hLo⟩ := expandedBulkDensity_lower hδ hδ'
  obtain ⟨C,hC,hHi⟩ := expandedBulkDensity_upper hδ hδ'
  have h := expanded_partition_disk_comparison_uniform hδ hδ' P hW hL hz hb hP
    (by positivity : 0 < Real.sqrt C * K) (by positivity : 0 < Real.sqrt c * r)
    (by positivity : 0 < Real.sqrt C * r) hε
  filter_upwards [h] with n hn u hu
  let d := Real.sqrt (bulkMeanDensityLimit (W n) (z n))
  let s := Real.sqrt ((W n*L n:ℕ):ℝ)
  let t := poissonCutScale W L z n
  have h₁ : Real.sqrt c ≤ d := Real.sqrt_le_sqrt (hLo _ (hW n) _ (hz n))
  have h₂ : d ≤ Real.sqrt C := Real.sqrt_le_sqrt (hHi _ (hW n) _ (hz n))
  have hd := (Real.sqrt_pos.mpr hc).trans_le h₁
  have he : t = s*d := Real.sqrt_mul (Nat.cast_nonneg _) _
  have hcent : ‖d • u‖ ≤ Real.sqrt C * K := by
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_le_mul h₂ hu (norm_nonneg _) (Real.sqrt_nonneg _)
  have hrad : d*r ∈ Icc (Real.sqrt c*r) (Real.sqrt C*r) :=
    ⟨mul_le_mul_of_nonneg_right h₁ hr.le, mul_le_mul_of_nonneg_right h₂ hr.le⟩
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun A ↦ ?_)))
    (hn (d • u) hcent (d*r) hrad)
  exact congrArg₂ (fun a b : ℝ ↦ |a-b|)
    (physical_disk_rescale (fun j ↦ orderedEigenvalues A j-z n) hd he u r)
    (physical_disk_rescale (fun j : (P n).LeafEigenvalue (W n) ↦
      orderedEigenvalues ((P n).leafMatrix (cutPeriodicWrap A) j.1) j.2-z n) hd he u r)

private theorem physical_leaf_count_eq_sum {I : Type*} [Fintype I] (x : I → ℂ) (B : Set ℂ) :
    (finitePointWindowCount x B : ℝ) = ∑ j, B.indicator (1 : ℂ → ℝ) (x j) := by
  classical
  rw [finitePointWindowCount, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : x j ∈ B <;> simp [hj]

/-- The cut and the ring have asymptotically equal counts in L¹ in the
coupling given by deleting precisely the edges of the chosen partition. -/
theorem expanded_physical_window_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    let s := fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      |(scaledBandWindowCount (s n) (z n) B A : ℝ) -
        (finitePointWindowCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) B : ℝ)|
        ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  intro s
  let μ n := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX n : Measurable (X n) := measurable_unfoldedRingEigenvalues _ _
  have hY n : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues _ _
  have harea (R : ℝ) (hR : 0<R) :
      ∃ C≥0, ∀ᶠ n in atTop, ∀ T : Set ℂ, MeasurableSet T → T ⊆ closedBall (0:ℂ) R →
      (∫ A, (∑ j,T.indicator (1:ℂ→ℝ) (X n A j)) +
        (∑ j,T.indicator (1:ℂ→ℝ) (Y n A j)) ∂μ n) ≤ C * volume.real T := by
    obtain ⟨C,hC,hUpper⟩ := expandedBulkDensity_upper hδ hδ'
    refine ⟨2*(C+1),by positivity,?_⟩
    have h := expanded_partition_density_counts_eventually (L:=L) hδ hδ' hR.le zero_lt_one
      (Eventually.of_forall hW) (tendsto_expandedPartitionBlocks_div hW hb)
    filter_upwards [hP,h] with n hp hn T hT hs
    obtain ⟨hx,hy⟩ := hn (P n) hp.min _ (hz n) T hT hs
    rw [integral_add (integrable_configurationWindowCount _ (hX n) hT)
      (integrable_configurationWindowCount _ (hY n) hT)]
    simp_rw [scaledBandWindowCount_cast_eq_sum] at hx
    have hν := mul_le_mul_of_nonneg_right (hUpper _ (hW n) _ (hz n))
      (measureReal_nonneg (μ:=volume) (s:=T))
    refine (add_le_add (sub_le_iff_le_add.mp (abs_le.mp hx).2)
      (sub_le_iff_le_add.mp (abs_le.mp hy).2)).trans ?_
    linarith
  simp_rw [scaledBandWindowCount_cast_eq_sum, physical_leaf_count_eq_sum]
  exact tendsto_integral_abs_configurationWindowCount_sub_zero μ X Y hX hY harea
    (expanded_physical_disk_comparison hδ hδ' P hW hL hz hb hP) hB hBb

open FinitePlanarPoisson

/-- All counts use the same realization, without separation or assumptions
on the intersections of the windows. The assertion includes the actual
probability of disagreement and the induced distances between laws. -/
theorem expanded_physical_joint_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {I : Type} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i)) :
    let s := fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)
    let μ n := matrixLaw (W n) (L n)
    let X (n : ℕ) (A : BandMatrix (W n) (L n)) (i : I) := scaledBandWindowCount (s n) (z n) (B i) A
    let Y (n : ℕ) (A : BandMatrix (W n) (L n)) (i : I) :=
      finitePointWindowCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) (B i)
    Tendsto (fun n ↦ ∫ A, crossoverCountVectorCost (X n A) (Y n A) ∂μ n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (μ n).real {A | X n A ≠ Y n A}) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ countWassersteinOne ((μ n).map (X n)) ((μ n).map (Y n))) atTop (𝓝 0) ∧
    TendstoUniformly (fun n S ↦ |((μ n).map (X n)).real S - ((μ n).map (Y n)).real S|)
      (fun _ ↦ 0) atTop := by
  intro s μ X Y
  have hy n := (P n).measurable_unfoldedRingLeafEigenvalues (W:=W n) (s n) (z n)
  refine expanded_count_joint_tendsto μ X Y
    (fun n ↦ measurable_scaledBandWindowCountVector (s n) (z n) hB)
    (fun n ↦ Measurable.of_eval fun i ↦ measurable_finitePointWindowCount (hy n) (hB i)) ?_ ?_
  · exact fun n i ↦ ((integrable_scaledBandWindowCount_real (μ n) (s n) (z n) (hB i)).sub
      (integrable_finitePointWindowCount_real (μ n) (hy n) (hB i))).abs
  · exact fun i ↦ expanded_physical_window_comparison hδ hδ' P hW hL hz hb hP (hB i) (hBb i)

end NHBandPoisson

