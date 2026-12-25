module

public import NHBandPoisson.ExpandedPartitionMarksDisk
public import NHBandPoisson.RevisedRingDensityRate

/-! Section 7.3, Step 5. The expected number of failures of the good-mark
test in an unfolded disk can be made arbitrarily small. This holds for
all bandwidth sequences in the Poisson range, including fixed widths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {δ : ℝ}

/-- Unfolding by the actual density is uniformly nondegenerate in the bulk. -/
theorem expanded_partition_cut_scale (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n)
    (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop) :
    ∃ a > 0, (∀ n, 0 < poissonCutScale W L z n) ∧ Tendsto (poissonCutScale W L z) atTop atTop ∧
      ∀ n, a * ((W n * L n:ℕ):ℝ) ≤ (poissonCutScale W L z n)^2 := by
  obtain ⟨a,ha,hLower⟩ := expandedBulkDensity_lower hδ hδ'
  let ν n := bulkMeanDensityLimit (W n) (z n)
  have hν (n : ℕ) : a ≤ ν n := hLower _ (hW n) _ (hz n)
  have hN : Tendsto (fun n ↦ W n * L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ (hW n))
      (tendsto_length_of_poissonAspectRoot hW hb)
  have hN₀ (n : ℕ) : (0:ℝ) < ((W n * L n:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (hW n) (hL n)
  have hlow (n : ℕ) : a * ((W n * L n:ℕ):ℝ) ≤ ((W n * L n:ℕ):ℝ) * ν n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le
  have hpos (n : ℕ) := (mul_pos ha (hN₀ n)).trans_le (hlow n)
  refine ⟨a,ha,fun n ↦ Real.sqrt_pos_of_pos (hpos n),?_,fun n ↦ ?_⟩
  · exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono hlow
      ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop ha))
  · exact (hlow n).trans_eq (Real.sq_sqrt (hpos n).le).symm

/-- A common threshold for every balanced partition and any positive
spectral scale bounded below by a fixed multiple of √N. -/
theorem expanded_partition_bad_marks_scaled (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} {t : ℕ → ℝ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {a : ℝ} (ha : 0 < a) (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hSN : ∀ n, a * ((W n * L n:ℕ):ℝ) ≤ (t n)^2) :
    ∀ R > 0, ∀ ε > 0, ∃ c > 0, ∀ᶠ n in atTop,
      (∫⁻ X, poissonBadLoss ((P n).unfoldedRingLeafEigenvalues (t n) (z n) X) R
        (poissonCutGood (P n)
          (fun j ↦ expandedPartitionCore (W n) (L n) ((P n).leafLength j)) X
          (expandedPartitionThreshold (W n) (L n) c)) ∂matrixLaw (W n) (L n)) ≤
        ENNReal.ofReal ε := by
  intro R hR ε hε
  let V := Real.pi * R^2 / a
  have hV : 0 < V := by unfold V; positivity
  have hE := div_pos hε hV
  obtain ⟨c,hc,M,κ,hκ,hCost⟩ :=
    expanded_partition_bad_marks_disk (by positivity : 0 < δ/2) (by linarith) hE
  have hrim : Tendsto (fun n ↦ 24 / Real.sqrt (expandedPartitionScale (W n) (L n)))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_expandedPartitionScale hW hb))).const_mul 24
  refine ⟨c,hc,?_⟩
  filter_upwards [hP, (tendsto_expandedPartitionBlocks_div hW hb).eventually_ge_atTop (M:ℝ),
    hrim.eventually_le_const hκ, htop.eventually_ge_atTop (8*R/δ)] with n hp hk hr hBig
  have hM : M * W n ≤ expandedPartitionBlocks (W n) (L n) := by
    have hw := hW n
    exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < W n)).mp hk
  have hball : ball (z n) (R/t n) ⊆ bulk (δ/2) := by
    have hGeo : (‖(0:ℂ)‖+R)/t n ≤ δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ (ht n)).mpr
      linarith [(div_le_iff₀ hδ).mp hBig]
    have hh := unfolded_closedBall_subset_bulk hδ hδ'.le (ht n) (hz n) hGeo
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans hh
  refine (hCost _ _ (hW n) (hL n) (P n) hp hM hr (z n) (t n) R (ht n) hR hball).trans ?_
  refine (poisson_mark_area_le hE.le (ht n) hR ha (hSN n) (z n)).trans_eq ?_
  change ENNReal.ofReal (ε/V * V) = _
  rw [div_mul_cancel₀ _ hV.ne']

/-- Good marks for the full Poisson range with the density normalization
of Theorem 1.3. The scale for the derivative test is `c W` in (6.3) and
`c` otherwise. Both choices use the same constant `c`. -/
theorem expanded_partition_bad_marks (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n)) :
    ∀ R > 0, ∀ ε > 0, ∃ c > 0, ∀ᶠ n in atTop,
      (∫⁻ X, poissonBadLoss ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) X) R
        (poissonCutGood (P n)
          (fun j ↦ expandedPartitionCore (W n) (L n) ((P n).leafLength j)) X
          (expandedPartitionThreshold (W n) (L n) c)) ∂matrixLaw (W n) (L n)) ≤
        ENNReal.ofReal ε := by
  obtain ⟨a,ha,ht,htop,hSN⟩ := expanded_partition_cut_scale hδ hδ' W L z hW hL hz hb
  exact expanded_partition_bad_marks_scaled hδ hδ' P hW hL hz hb hP ha ht htop hSN

end NHBandPoisson
