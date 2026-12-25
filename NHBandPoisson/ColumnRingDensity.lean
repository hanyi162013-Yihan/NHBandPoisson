module

public import NHBandPoisson.ColumnDensityScales

/-! The ring conclusion of Proposition C.1. The spectral-column
comparison is only needed up to a fixed multiple of W log(2W).
Beyond that scale use the verified finite-volume comparison. -/

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

namespace NHBandPoisson

/-- The output of the ring cofactor comparison in Appendix C.6. -/
def RingColumnComparison : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A : ℝ, 0 < A → ∃ C > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, W ≤ n → (n : ℝ) ≤ A * ((W : ℝ) * Real.log (2 * (W : ℝ))) →
      ∀ z ∈ bulk δ, |(finiteRingDensity W n z).toReal -
        (columnRingMarked W n z).toReal / (1 - ‖z‖ ^ 2)| ≤
          C * (columnEta W + columnEta W ^ 3 * n)

/-- The improved estimate in Theorem 1.2. -/
def ExpandedBulkDensityRate (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∀ᶠ W : ℕ in atTop,
    ∀ z ∈ bulk δ, |Real.pi * ν W z - 1| ≤
      C * ((W : ℝ) ^ (-(1/2 : ℝ)) * Real.log (2 * (W : ℝ)) ^ (5/2 : ℝ))

theorem columnRing_uniform_rate (h : RingColumnComparison) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ z ∈ bulk δ,
      |bulkMeanDensityLimit W z - Real.pi⁻¹| ≤ D * columnDensityRate W ∧
      ∀ n : ℕ, W ≤ n → |(finiteRingDensity W n z).toReal - Real.pi⁻¹| ≤ D * columnDensityRate W := by
  obtain ⟨K,hK,C,hC,hLong⟩ := exists_columnLongRing_error hδ hδ'
  let κ := K + 1
  have hκ : 0 < κ := by unfold κ; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 8 * κ + 12 / Real.log 2
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨B,hB,hcmp⟩ := h δ hδ hδ' A hA
  let M := (1 + δ⁻¹) * (B * (1 + A))
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M + 2 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_columnLog, hcmp] with W hW hl hc z hz
  let L := growingDensityReferenceRingBlocks κ W
  have hw : 0 < W := hW
  have hx : 0 ≤ columnDensityRate W := (Real.sqrt_nonneg _).trans (columnEta_le_rate hl)
  obtain ⟨_,hlo,hhi⟩ := growingDensityReferenceRingBlocks_bounds hκ hw
  have hwL : W ≤ L := by
    have h₀ : (1 : ℝ) ≤ 8 * κ := by unfold κ; linarith
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg W) hl
    exact Nat.cast_le (α := ℝ) |>.mp (h₁.trans
      ((le_mul_of_one_le_left (le_trans (Nat.cast_nonneg W) h₁) h₀).trans hlo))
  have hshort (n : ℕ) (hn : W ≤ n) (hn' : n ≤ L) :
      |(finiteRingDensity W n z).toReal - Real.pi⁻¹| ≤ M * columnDensityRate W := by
    have hsize : (n : ℝ) ≤ A * ((W : ℝ) * Real.log (2 * (W : ℝ))) :=
      (Nat.cast_le.mpr hn').trans hhi
    have hη : 0 ≤ columnEta W := Real.sqrt_nonneg _
    refine (columnRing_bound hw (hw.trans_le hn) hδ (by positivity) (hc n hn hsize) z hz).trans ?_
    unfold M
    rw [mul_assoc (1 + δ⁻¹) (B * _), mul_assoc B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (columnRing_error_scale hW hl hsize) hB.le) (by positivity)
  have hlong (n : ℕ) (hn : L ≤ n) :
      |(finiteRingDensity W n z).toReal - bulkMeanDensityLimit W z| ≤ C * columnDensityRate W :=
    (hLong κ (by unfold κ; linarith) W hw n hn z hz).trans
      (mul_le_mul_of_nonneg_left (columnInv_fifth_le_rate hW hl) hC.le)
  have hinf : |bulkMeanDensityLimit W z - Real.pi⁻¹| ≤ (M + C) * columnDensityRate W := by
    refine (abs_sub_le _ (finiteRingDensity W L z).toReal _).trans ?_
    rw [abs_sub_comm (bulkMeanDensityLimit W z), add_mul, add_comm (M * _)]
    exact add_le_add (hlong L le_rfl) (hshort L hwL le_rfl)
  refine ⟨hinf.trans (mul_le_mul_of_nonneg_right (by linarith) hx), ?_⟩
  intro n hn
  rcases le_total n L with hle | hge
  · exact (hshort n hn hle).trans (mul_le_mul_of_nonneg_right (by linarith) hx)
  · exact (abs_sub_le _ (bulkMeanDensityLimit W z) _).trans
      ((add_le_add (hlong n hge) hinf).trans_eq (by ring))

theorem expandedBulkDensityRate_of_column (h : RingColumnComparison) :
    ExpandedBulkDensityRate bulkMeanDensityLimit := by
  intro δ hδ hδ'
  obtain ⟨D,hD,hb⟩ := columnRing_uniform_rate h hδ hδ'
  refine ⟨Real.pi * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,hb] with W hW hw z hz
  rw [← columnDensityRate_eq hW, mul_assoc, ← mul_inv_cancel₀ Real.pi_pos.ne', ← mul_sub,
    abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (hw z hz).1 Real.pi_pos.le

theorem column_width_ge_ratio {M W n : ℕ} (hW : 1 ≤ W) (hM : M * W ≤ n) (hn : n^3 ≤ W^5) :
    M ≤ W := by
  have hW' : 0 < W := hW
  by_contra! h
  have ht : W ^ 2 < n := by
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_right h hW').trans_le hM
  have hle : W ^ 5 ≤ (W ^ 2) ^ 3 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hW' (by decide)
  exact (not_lt_of_ge (hn.trans hle)) (Nat.pow_lt_pow_left ht (by decide))

theorem poissonColumnOnePoint_ring_of_comparison (h : RingColumnComparison) :
    PoissonColumnOnePoint finiteRingDensity := by
  intro δ hδ hδ' ε hε
  obtain ⟨D,hD,hb⟩ := columnRing_uniform_rate h hδ hδ'
  have ht := tendsto_columnDensityRate.const_mul D
  rw [mul_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (hb.and (ht.eventually (gt_mem_nhds hε))))
  refine ⟨M,?_⟩
  intro W n hW hmn hn z hz
  obtain ⟨_,hw,hs⟩ := hM W (column_width_ge_ratio hW hmn hn)
  have hn' : W ≤ n := (Nat.le_mul_of_pos_left _ (hM M le_rfl).1).trans hmn
  exact ((hw z hz).2 n hn').trans_lt hs

end NHBandPoisson
