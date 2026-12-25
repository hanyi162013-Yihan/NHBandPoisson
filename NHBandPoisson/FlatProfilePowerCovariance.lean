module

public import NHBandPoisson.EigenlineSitePowerMomentLimit

/-! On nearly uniform block mass profiles all power-weight rows become
parallel. The whole-eigenline covariance then approaches the spherical
one-block covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix

namespace NHBandPoisson

variable {L : ℕ}

theorem unitBlockPowerWeights_scale (k : ℕ) (a : Fin L → ℝ) {t : ℝ} (ht : 0 < t) :
    unitBlockPowerWeights k (fun b ↦ t * a b) = unitBlockPowerWeights k a := by
  funext b
  let R := ∑ j, ((a j) ^ k) ^ 2
  have hSum : (∑ j, ((t * a j) ^ k) ^ 2) = (t ^ k) ^ 2 * R := by
    simp only [R, mul_pow, Finset.mul_sum]
  have hk : 0 < t ^ k := pow_pos ht _
  unfold unitBlockPowerWeights
  rw [hSum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le, mul_pow]
  exact mul_div_mul_left _ _ hk.ne'

def relativeBlockPowerAverage (k : ℕ) (m : Fin L → ℝ) : ℝ :=
  (∑ b, ((L : ℝ) * m b) ^ k) / (L : ℝ)

theorem powerWeightGram_unitBlockPowerWeights (hL : 0 < L) {I : Type*} [Fintype I]
    (p : I → ℕ) (m : Fin L → ℝ) (i j : I) :
    powerWeightGram (fun k ↦ unitBlockPowerWeights (p k) m) i j =
      relativeBlockPowerAverage (p i + p j) m /
        (Real.sqrt (relativeBlockPowerAverage (2 * p i) m) *
          Real.sqrt (relativeBlockPowerAverage (2 * p j) m)) := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  let u (b : Fin L) := (L : ℝ) * m b
  have hEq : (fun k ↦ unitBlockPowerWeights (p k) u) =
      (fun k ↦ unitBlockPowerWeights (p k) m) := funext fun k ↦ unitBlockPowerWeights_scale (p k) m hL₀
  rw [← hEq]
  let A := ∑ b, (u b) ^ (p i + p j)
  let B := ∑ b, ((u b) ^ p i) ^ 2
  let C := ∑ b, ((u b) ^ p j) ^ 2
  have hNum : relativeBlockPowerAverage (p i + p j) m = A / (L : ℝ) := rfl
  have hBi : relativeBlockPowerAverage (2 * p i) m = B / (L : ℝ) := by
    simp only [relativeBlockPowerAverage, B, u, Nat.mul_comm 2 (p i), pow_mul]
  have hCj : relativeBlockPowerAverage (2 * p j) m = C / (L : ℝ) := by
    simp only [relativeBlockPowerAverage, C, u, Nat.mul_comm 2 (p j), pow_mul]
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hNum, hBi, hCj, Real.sqrt_div hB, Real.sqrt_div hC, div_mul_div_comm, ← pow_two (Real.sqrt _),
    Real.sq_sqrt hL₀.le, div_div_div_cancel_right₀ hL₀.ne']
  unfold powerWeightGram unitBlockPowerWeights
  change (∑ b, ((u b) ^ p i / Real.sqrt B) * ((u b) ^ p j / Real.sqrt C)) =
    A / (Real.sqrt B * Real.sqrt C)
  simp only [div_mul_div_comm, ← pow_add, ← Finset.sum_div, A]

theorem tendsto_relativeBlockPowerAverage_of_flat (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (m : ∀ n, Fin (L n) → ℝ)
    (hFlat : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε) (k : ℕ) :
    Tendsto (fun n ↦ relativeBlockPowerAverage k (m n)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hPow : ContinuousAt (fun x : ℝ ↦ x ^ k) 1 := (continuous_pow _).continuousAt
  obtain ⟨δ, hδ, hLocal⟩ := Metric.continuousAt_iff.mp hPow (ε / 2) (half_pos hε)
  filter_upwards [hFlat (δ / 2) (half_pos hδ)] with n hn
  let w (b : Fin (L n)) := (L n : ℝ) * m n b
  have hTerm (b : Fin (L n)) : |w b ^ k - 1| ≤ ε / 2 := by
    have hb := hLocal (x := w b) (by rw [Real.dist_eq]; exact (hn b).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq, one_pow] at hb
    exact hb.le
  have hPos : (0 : ℝ) < L n := by exact_mod_cast hL n
  have hIdentity : relativeBlockPowerAverage k (m n) - 1 =
      (∑ b, (w b ^ k - 1)) / (L n : ℝ) := by
    simp only [relativeBlockPowerAverage, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (∑ b, w b ^ k) / (L n : ℝ) - 1 = _
    rw [sub_div, div_self hPos.ne']
  rw [Real.dist_eq, hIdentity, abs_div, abs_of_pos hPos]
  have hSum : |(∑ b, (w b ^ k - 1))| ≤ (L n : ℝ) * (ε / 2) := by
    calc
      _ ≤ ∑ b, |w b ^ k - 1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (L n), ε / 2 := Finset.sum_le_sum fun b _ ↦ hTerm b
      _ = _ := by simp [nsmul_eq_mul]
  exact ((div_le_iff₀ hPos).mpr (hSum.trans_eq (mul_comm _ _))).trans_lt (half_lt_self hε)

theorem tendsto_powerWeightGram_of_flat {I : Type*} [Fintype I] (p : I → ℕ)
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (m : ∀ n, Fin (L n) → ℝ)
    (hFlat : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε) (i j : I) :
    Tendsto (fun n ↦ powerWeightGram (fun k ↦ unitBlockPowerWeights (p k) (m n)) i j) atTop (𝓝 1) := by
  simp_rw [powerWeightGram_unitBlockPowerWeights (hL _)]
  have hA := tendsto_relativeBlockPowerAverage_of_flat L hL m hFlat (p i + p j)
  have hB (r : ℕ) : Tendsto (fun n ↦ Real.sqrt (relativeBlockPowerAverage r (m n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_relativeBlockPowerAverage_of_flat L hL m hFlat r)
  have h := hA.div ((hB (2 * p i)).mul (hB (2 * p j))) (by simp)
  rw [mul_one, div_one] at h
  exact h

end NHBandPoisson
