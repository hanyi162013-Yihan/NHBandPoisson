module

public import NHBandPoisson.GinibreRadialAngularSuppression
public import NHBandPoisson.GinibreOutsideChartIntegrand

/-! The ordinary angular penalty survives arbitrary spatial microscopic
sources. At exceptional radial sites only the aligned radial bound is used. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem norm_prod_ginibreRingSpatialOrdinary_le_aligned_mul_angular_penalty
    (hL : 3 ≤ l + 1) (n : ℕ) (z : J → F → ℂ) (R : J → M) (Y : J → ComplexUnitary F)
    (S : Finset J) {e δ qMax : ℝ} (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e)
    (hδ : 0 < δ) (heq : e ^ 2 ≤ qMax) (hR : ∀ i, (R i).PosSemidef)
    (hCone : ∀ i ∈ S, (R i - (δ : ℂ) • (1 : M)).PosSemidef) :
    let c := (δ / (δ + qMax)) ^ k * Real.exp (-(8 * (k : ℝ) ^ 2) / 18) / 18
    ‖∏ i : J, (ginibreRingOrdinaryRedistributedFactor (z i) R Y i) ^ n‖ ≤
      (∏ i : J, (R i + ((e ^ 2 : ℝ) : ℂ) • (1 : M)).det.re ^ n) *
        Real.exp (-c * (n : ℝ) * ∑ i ∈ S, ginibreRingAngularGap Y i) := by
  classical
  intro c
  let P (i : J) := (R i + ((e ^ 2 : ℝ) : ℂ) • (1 : M)).det.re ^ n
  let g (i : J) := if i ∈ S then ginibreRingAngularGap Y i else 0
  have hP (i : J) : 0 ≤ P i := pow_nonneg (Complex.nonneg_iff.mp
    ((hR i).add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e, rfl⟩))).det_nonneg).1 _
  have hBound (i : J) : ‖ginibreRingOrdinaryRedistributedFactor (z i) R Y i‖ ^ n ≤
      P i * Real.exp (-c * (n : ℝ) * g i) := by
    by_cases hi : i ∈ S
    · rw [show g i = ginibreRingAngularGap Y i from ite_eq_left hi]
      exact ginibreRingOrdinary_pow_le_aligned_mul_exp_on_cone hL n (z i) R Y i
        (hR i) he (hz i) hδ heq (hCone i hi)
    · have h₁ := norm_det_ginibreRingOrdinary_redistributed_le hL (z i) R Y i (hR i) he (hz i)
      have hPos : 0 ≤ (1 - Real.exp (-ginibreRingAngularGap Y i / 18)) * (R i).det.re := by
        exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (ginibreRingAngularGap_range Y i).1) (by norm_num))))
          (Complex.nonneg_iff.mp (hR i).det_nonneg).1
      have hPow := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (sub_le_self _ hPos)) n
      simpa only [g, ite_eq_right hi, mul_zero, Real.exp_zero, mul_one, P,
        ginibreRingOrdinaryRedistributedFactor] using hPow
  rw [norm_prod]
  simp only [norm_pow]
  refine (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) _) (fun i _ => hBound i)).trans_eq ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  have hSum : ∑ i, g i = ∑ i ∈ S, ginibreRingAngularGap Y i := by
    rw [show S = Finset.univ.filter (· ∈ S) by ext i; simp, Finset.sum_filter]
  rw [hSum]

theorem norm_prod_ginibreRingSpatialOrdinary_le_global_angular_penalty
    (hL : 3 ≤ l + 1) (n : ℕ) (z : J → F → ℂ) (R : J → M) (Y : J → ComplexUnitary F)
    (D : Finset J) {e δ qMax c : ℝ} (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e)
    (hδ : 0 < δ) (heq : e ^ 2 ≤ qMax) (hR : ∀ i, (R i).PosSemidef)
    (hCone : ∀ i ∉ D, (R i - (δ : ℂ) • (1 : M)).PosSemidef)
    (hc : 0 ≤ c) (hc₀ : c ≤ (δ / (δ + qMax)) ^ k * Real.exp (-(8 * (k : ℝ) ^ 2) / 18) / 18) :
    ‖∏ i : J, (ginibreRingOrdinaryRedistributedFactor (z i) R Y i) ^ n‖ ≤
      (∏ i : J, (R i + ((e ^ 2 : ℝ) : ℂ) • (1 : M)).det.re ^ n) *
        (Real.exp (-c * (n : ℝ) * ∑ i, ginibreRingAngularGap Y i) *
          (Real.exp (c * (n : ℝ) * (8 * (k : ℝ) ^ 2))) ^ D.card) := by
  classical
  let S := Finset.univ \ D
  let g (i : J) := ginibreRingAngularGap Y i
  let c₀ := (δ / (δ + qMax)) ^ k * Real.exp (-(8 * (k : ℝ) ^ 2) / 18) / 18
  have hCone' (i : J) (hi : i ∈ S) := hCone i (Finset.mem_sdiff.mp hi).2
  have h := norm_prod_ginibreRingSpatialOrdinary_le_aligned_mul_angular_penalty hL n z R Y S he hz
    hδ heq hR hCone'
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hPartition : ∑ i ∈ S, g i = (∑ i, g i) - ∑ i ∈ D, g i :=
      Finset.sum_sdiff_eq_sub (Finset.subset_univ D)
    have hD : ∑ i ∈ D, g i ≤ (D.card : ℝ) * (8 * (k : ℝ) ^ 2) :=
      (Finset.sum_le_sum fun i _ => (ginibreRingAngularGap_range Y i).2).trans_eq (by simp [nsmul_eq_mul])
    calc
      -c₀ * (n : ℝ) * ∑ i ∈ S, g i ≤ -c * (n : ℝ) * ∑ i ∈ S, g i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc₀) (by positivity))
          (Finset.sum_nonneg fun i _ => (ginibreRingAngularGap_range Y i).1)
      _ ≤ _ := by
        rw [hPartition]
        nlinarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ c * (n : ℝ) by positivity)]
  · exact Finset.prod_nonneg fun i _ => pow_nonneg (Complex.nonneg_iff.mp
      ((hR i).add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e, rfl⟩))).det_nonneg).1 _

end NHBandPoisson
