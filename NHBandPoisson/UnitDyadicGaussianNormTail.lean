module

public import NHBandPoisson.UnitDyadicFineGridNormBound
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Real

/-! A fixed dyadic grid retains the marginal Gaussian exponent, while
the remaining edges contribute a faster Gaussian tail as the grid is refined. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem exp_neg_mul_nineEighths_pow_le {u : ℝ} (hu : 0 ≤ u)
    (hSmall : Real.exp (-u / 8) ≤ 1 / 4) (j : ℕ) :
    Real.exp (-u * (9 / 8 : ℝ) ^ j) ≤ Real.exp (-u) * (1 / 4 : ℝ) ^ j := by
  have hj : (1 : ℝ) + j / 8 ≤ (9 / 8 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 9 / 8),
        Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ Real.exp (-u + (j : ℝ) * (-u / 8)) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hj hu])
    _ = Real.exp (-u) * (Real.exp (-u / 8)) ^ j := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_nonneg _) hSmall j) (Real.exp_nonneg _)

theorem measureReal_norm_gt_le_of_unitDyadicGaussianBounds [MeasurableSpace C(unitInterval, ℝ)]
    (μ : Measure C(unitInterval, ℝ)) [IsFiniteMeasure μ] {D B : ℝ} (hD : 0 ≤ D)
    (hPoint : ∀ t : unitInterval, ∀ x ≥ 0,
      μ.real {f | x < |f t|} ≤ 2 * Real.exp (-B * x ^ 2))
    (hEdge : ∀ l : ℕ, ∀ i : Fin (2 ^ l), ∀ x ≥ 0,
      μ.real {f | x < dist (f (unitDyadicGrid l i.castSucc)) (f (unitDyadicGrid l i.succ))} ≤
        2 * Real.exp (-D * (2 : ℝ) ^ l * x ^ 2 / 2))
    (m : ℕ) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hSmall : Real.exp (-(D * (2 : ℝ) ^ m * C ^ 2) / 8) ≤ 1 / 4) :
    μ.real {f | a + 4 * C < ‖f‖} ≤ 2 * ((2 : ℝ) ^ m + 1) * Real.exp (-B * a ^ 2) +
      (2 : ℝ) ^ (m + 3) * Real.exp (-(D * (2 : ℝ) ^ m * C ^ 2)) := by
  let ρ : ℝ := 3 / 4
  let u := D * (2 : ℝ) ^ m * C ^ 2
  let V (i : Fin (2 ^ m + 1)) : Set C(unitInterval, ℝ) := {f | a < |f (unitDyadicGrid m i)|}
  let E (j : ℕ) (i : Fin (2 ^ (m + j + 1))) : Set C(unitInterval, ℝ) :=
    {f | C * ρ ^ j < dist (f (unitDyadicGrid (m + j + 1) i.castSucc))
      (f (unitDyadicGrid (m + j + 1) i.succ))}
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hSub : {f | a + 4 * C < ‖f‖} ⊆ (⋃ i, V i) ∪ ⋃ j, ⋃ i, E j i := by
    intro f hf
    by_contra h
    have hV (i : Fin (2 ^ m + 1)) : |f (unitDyadicGrid m i)| ≤ a :=
      le_of_not_gt fun hi ↦ h (Or.inl (mem_iUnion.mpr ⟨i, hi⟩))
    have hE (j : ℕ) (i : Fin (2 ^ (m + j + 1))) :
        dist (f (unitDyadicGrid (m + j + 1) i.castSucc))
          (f (unitDyadicGrid (m + j + 1) i.succ)) ≤ C * ρ ^ j :=
      le_of_not_gt fun hi ↦ h (Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hi⟩⟩))
    have hNorm := norm_le_of_unitDyadicFineGrid f m ha hC
      (by norm_num [ρ] : 0 ≤ ρ) (by norm_num [ρ] : ρ < 1) hV hE
    have he : C / (1 - ρ) = 4 * C := by norm_num [ρ]; ring
    exact (not_le_of_gt hf) (he ▸ hNorm)
  have hCoarse : μ.real (⋃ i, V i) ≤ 2 * ((2 : ℝ) ^ m + 1) * Real.exp (-B * a ^ 2) := by
    refine (measureReal_iUnion_fintype_le V).trans ?_
    calc
      _ ≤ ∑ _ : Fin (2 ^ m + 1), 2 * Real.exp (-B * a ^ 2) :=
        Finset.sum_le_sum (fun i _ ↦ hPoint (unitDyadicGrid m i) a ha)
      _ = _ := by simp; ring
  have hLevel (j : ℕ) : μ.real (⋃ i, E j i) ≤
      ((2 : ℝ) ^ (m + 2) * Real.exp (-u)) * (1 / 2 : ℝ) ^ j := by
    have hPow : (ρ ^ j) ^ 2 = (ρ ^ 2) ^ j := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    have he : -D * (2 : ℝ) ^ (m + j + 1) * (C * ρ ^ j) ^ 2 / 2 =
        -u * (9 / 8 : ℝ) ^ j := by
      dsimp only [u]
      rw [pow_succ, pow_add, mul_pow, hPow]
      calc
        _ = -(D * 2 ^ m * C ^ 2) * ((2 : ℝ) ^ j * (ρ ^ 2) ^ j) := by ring
        _ = _ := by rw [← mul_pow]; norm_num [ρ]
    have hg := exp_neg_mul_nineEighths_pow_le hu hSmall j
    refine (measureReal_iUnion_fintype_le (E j)).trans ?_
    calc
      _ ≤ ∑ _ : Fin (2 ^ (m + j + 1)), 2 * Real.exp (-u * (9 / 8 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [he] using hEdge (m + j + 1) i (C * ρ ^ j) (by positivity [show 0 ≤ ρ by norm_num [ρ]])
      _ = (2 : ℝ) ^ (m + j + 1) * (2 * Real.exp (-u * (9 / 8 : ℝ) ^ j)) := by simp
      _ ≤ (2 : ℝ) ^ (m + j + 1) * (2 * (Real.exp (-u) * (1 / 4 : ℝ) ^ j)) := by gcongr
      _ = _ := by
        rw [pow_succ, pow_add, pow_add, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
        rw [show ∀ (x y z : ℝ), x * y * 2 * (2 * (z * (1 / 4 : ℝ) ^ j)) =
            (x * 4 * z) * (y * (1 / 4 : ℝ) ^ j) by intro x y z; ring]
        rw [← mul_pow]
        norm_num
  let K := (2 : ℝ) ^ (m + 2) * Real.exp (-u)
  have hFine : μ.real (⋃ j, ⋃ i, E j i) ≤ (2 : ℝ) ^ (m + 3) * Real.exp (-u) := by
    have hEN (j : ℕ) : μ (⋃ i, E j i) ≤ ENNReal.ofReal (K * (1 / 2 : ℝ) ^ j) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hLevel j)
    have hes : μ (⋃ j, ⋃ i, E j i) ≤ ENNReal.ofReal (K * 2) := by
      calc
        _ ≤ ∑' j, μ (⋃ i, E j i) := measure_iUnion_le _
        _ ≤ ∑' j, ENNReal.ofReal (K * (1 / 2 : ℝ) ^ j) := ENNReal.tsum_le_tsum hEN
        _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left K),
            tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
          norm_num
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hes
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact h.trans_eq (by dsimp only [K]; rw [pow_succ]; ring)
  exact ((measureReal_mono (μ := μ) hSub).trans (measureReal_union_le _ _)).trans (add_le_add hCoarse hFine)

end NHBandPoisson

