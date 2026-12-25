module

public import NHBandPoisson.ColumnRingDensity

/-! The path error in Appendix C.7 tends to zero for all lengths
needed by Section 7.3, including arbitrarily slow divergence of n/W. -/

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

namespace NHBandPoisson

/-- The residual in the radial equation after including the path ends. -/
def OpenColumnComparison : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, W ≤ n → n ≤ W^2 → ∀ z ∈ bulk δ, |(finiteOpenDensity W n z).toReal -
      (columnOpenMarked W n z).toReal / (1 - ‖z‖ ^ 2)| ≤
        C * (columnEta W + (n : ℝ)⁻¹ + Real.sqrt ((W : ℝ) / n))

private theorem path_aspect_error_tendsto :
    Tendsto (fun M : ℕ ↦ Real.sqrt (M : ℝ)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  simpa using h

theorem column_path_error_uniform {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ W n : ℕ, 1 ≤ W → M * W ≤ n → n^3 ≤ W^5 →
      K * (columnEta W + (n : ℝ)⁻¹ + Real.sqrt ((W : ℝ) / n)) < ε := by
  have hWlim := (tendsto_columnDensityRate.const_mul 2).const_mul K
  have hMlim := path_aspect_error_tendsto.const_mul K
  rw [mul_zero,mul_zero] at hWlim
  rw [mul_zero] at hMlim
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_columnLog.and
    (hWlim.eventually (gt_mem_nhds (half_pos hε))))
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 1,
    hMlim.eventually (gt_mem_nhds (half_pos hε))] with M hM hM' hm W n hW hn hn'
  have hw : M ≤ W := column_width_ge_ratio hW hn hn'
  obtain ⟨hl,hsmall⟩ := hB W (hM.trans hw)
  have hwn : W ≤ n := (Nat.le_mul_of_pos_left _ hM').trans hn
  have hwr : (0 : ℝ) < W := by exact_mod_cast (show 0 < W from hW)
  have hnr : (0 : ℝ) < n := hwr.trans_le (Nat.cast_le.mpr hwn)
  have hmr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M from hM')
  have hη := columnEta_le_rate hl
  have hi : (n : ℝ)⁻¹ ≤ columnDensityRate W :=
    (inv_anti₀ hwr (Nat.cast_le.mpr hwn)).trans ((columnInv_le_eta hW hl).trans hη)
  have hs : Real.sqrt ((W : ℝ) / n) ≤ Real.sqrt (M : ℝ)⁻¹ := by
    apply Real.sqrt_le_sqrt
    rw [← one_div, div_le_div_iff₀ hnr hmr, one_mul, mul_comm]
    exact_mod_cast hn
  calc
    _ ≤ K * (2 * columnDensityRate W + Real.sqrt (M : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add (by linarith) hs) hK.le
    _ < ε := by rw [mul_add]; linarith only [hsmall,hm]

theorem poissonColumnOnePoint_open_of_comparison (h : OpenColumnComparison) :
    PoissonColumnOnePoint finiteOpenDensity := by
  intro δ hδ hδ' ε hε
  obtain ⟨C,hC,hc⟩ := h δ hδ hδ'
  obtain ⟨B,hB⟩ := eventually_atTop.mp hc
  obtain ⟨M,hM,hM',hbound⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop B).and
    (column_path_error_uniform (show 0 < (1 + δ⁻¹) * C by positivity) hε))).exists
  refine ⟨M,?_⟩
  intro W n hW hn hn' z hz
  have hw := column_width_ge_ratio hW hn hn'
  have hwn : W ≤ n := (Nat.le_mul_of_pos_left _ hM).trans hn
  have hsize : n ≤ W ^ 2 := by
    by_contra! hgt
    have hle : W ^ 5 ≤ (W ^ 2) ^ 3 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hW (by decide)
    exact (not_lt_of_ge (hn'.trans hle)) (Nat.pow_lt_pow_left hgt (by decide))
  have hη : 0 ≤ columnEta W := Real.sqrt_nonneg _
  have hb := columnOpen_bound hW (hW.trans hwn) hδ (by positivity)
    (hB W (hM'.trans hw) n hwn hsize) z hz
  exact hb.trans_lt (by rw [← mul_assoc]; exact hbound W n hW hn hn')

/-- The conclusions of Proposition C.1 from the two local column comparisons. -/
theorem column_proposition_C_1 (hr : RingColumnComparison) (hp : OpenColumnComparison) :
    ExpandedBulkDensityRate bulkMeanDensityLimit ∧ PoissonColumnOnePoint finiteRingDensity ∧
      PoissonColumnOnePoint finiteOpenDensity :=
  ⟨expandedBulkDensityRate_of_column hr, poissonColumnOnePoint_ring_of_comparison hr,
    poissonColumnOnePoint_open_of_comparison hp⟩

end NHBandPoisson
