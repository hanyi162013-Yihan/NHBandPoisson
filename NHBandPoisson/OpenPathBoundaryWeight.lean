module

public import NHBandPoisson.OpenPathClippedSignedLogError
public import Mathlib.Algebra.Order.Chebyshev

/-! A clipped fourth-power sum bounds the largest squared increment
and has vanishing fourth moment after division by the chain length. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def openPathBoundaryWeight {n : ℕ} (T : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ i, (min |x i| T) ^ 4) / ((n + 1 : ℕ) : ℝ)

theorem measurable_openPathBoundaryWeight (n : ℕ) (T : ℝ) :
    Measurable (openPathBoundaryWeight (n := n) T) := by
  unfold openPathBoundaryWeight
  fun_prop

theorem openPathBoundaryWeight_nonneg {n : ℕ} (T : ℝ) (x : Fin (n + 1) → ℝ) :
    0 ≤ openPathBoundaryWeight T x := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

theorem openPathBoundaryWeight_le_div_sqrt_length {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : Fin (n + 1) → ℝ) :
    openPathBoundaryWeight T x ≤ T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  let M : ℝ := (n + 1 : ℕ)
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hSum : (∑ i : Fin (n + 1), (min |x i| T) ^ 4) ≤ M * T ^ 4 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (n + 1)) _ ↦
      pow_le_pow_left₀ (le_min (abs_nonneg (x i)) hT) (min_le_right (|x i|) T) 4
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  change Real.sqrt (∑ i, (min |x i| T) ^ 4) / M ≤ T ^ 2 / Real.sqrt M
  apply (div_le_iff₀ hM).mpr
  refine (Real.sqrt_le_sqrt hSum).trans_eq ?_
  rw [Real.sqrt_mul hM.le, show T ^ 4 = (T ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg T)]
  calc
    _ = (T ^ 2 / Real.sqrt M) * Real.sqrt M ^ 2 := by field_simp [(Real.sqrt_pos.mpr hM).ne']
    _ = _ := by rw [Real.sq_sqrt hM.le]

theorem openPathBoundaryWeight_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : Fin (n + 1) → ℝ) :
    openPathBoundaryWeight T x ≤ T ^ 2 := by
  let M : ℝ := (n + 1 : ℕ)
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hSum : (∑ i : Fin (n + 1), (min |x i| T) ^ 4) ≤ M * T ^ 4 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (n + 1)) _ ↦
      pow_le_pow_left₀ (le_min (abs_nonneg (x i)) hT) (min_le_right (|x i|) T) 4
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  change Real.sqrt (∑ i, (min |x i| T) ^ 4) / M ≤ T ^ 2
  apply (div_le_iff₀ hM).mpr
  have hh : Real.sqrt (M * T ^ 4) ≤ T ^ 2 * M := by
    rw [Real.sqrt_mul hM.le, show T ^ 4 = (T ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg T)]
    have hs : Real.sqrt M ≤ M :=
      (Real.sqrt_le_sqrt (le_self_pow₀ hM₁ (by norm_num : (2 : ℕ) ≠ 0))).trans_eq (Real.sqrt_sq hM.le)
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg T)).trans_eq (mul_comm _ _)
  exact (Real.sqrt_le_sqrt hSum).trans hh

theorem sq_openPathIncrement_le_boundaryWeight {n : ℕ} {T : ℝ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ openPathIncrementCube n T) (i : Fin (n + 1)) :
    |x i| ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * openPathBoundaryWeight T x := by
  let M : ℝ := (n + 1 : ℕ)
  have hM : 0 < M := by unfold M; positivity
  have hSum : |x i| ^ 4 ≤ ∑ j, (min |x j| T) ^ 4 := by
    have h := Finset.single_le_sum (f := fun j ↦ (min |x j| T) ^ 4) (fun j _ ↦ by positivity)
      (Finset.mem_univ i)
    rwa [min_eq_left (mem_openPathIncrementCube.mp hx i)] at h
  change |x i| ^ 2 ≤ M * (Real.sqrt (∑ j, (min |x j| T) ^ 4) / M)
  rw [mul_div_cancel₀ _ hM.ne']
  have h := Real.sqrt_le_sqrt hSum
  rwa [show |x i| ^ 4 = (|x i| ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at h

theorem integral_openPathBoundaryWeight_four_le {q T : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hT : 0 ≤ T) (n : ℕ) :
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    let A := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9))) * (Nat.factorial 8 : ℝ)
    Integrable (fun x ↦ openPathBoundaryWeight T x ^ 4) μ ∧
      (∫ x, openPathBoundaryWeight T x ^ 4 ∂μ) ≤ A / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  intro μ A
  let X := Fin (n + 1) → ℝ
  let M : ℝ := (n + 1 : ℕ)
  let Z (x : X) (i : Fin (n + 1)) := (min |x i| T) ^ 4
  let μ₀ := openPathFlatQuadraticIncrementLaw q 1 n
  let _ : IsProbabilityMeasure μ₀ := by unfold μ₀ openPathFlatQuadraticIncrementLaw; infer_instance
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.toLp 2 X).symm.measurable.aemeasurable).mpr inferInstance
  have hM : 0 < M := by unfold M; positivity
  have hInt : Integrable (fun x : X ↦ openPathBoundaryWeight T x ^ 4) μ := by
    apply integrable_of_measurable_abs_le ((measurable_openPathBoundaryWeight n T).pow_const 4)
    intro x
    rw [abs_of_nonneg (pow_nonneg (openPathBoundaryWeight_nonneg _ _) _)]
    exact pow_le_pow_left₀ (openPathBoundaryWeight_nonneg _ _) (openPathBoundaryWeight_le hT x) _
  have hP (x : X) : openPathBoundaryWeight T x ^ 4 ≤ (∑ i, (min |x i| T) ^ 8) / M ^ 3 := by
    have hSum : 0 ≤ ∑ i, Z x i := Finset.sum_nonneg fun _ _ ↦ by unfold Z; positivity
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Z x)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    change (Real.sqrt (∑ i, Z x i) / M) ^ 4 ≤ _
    rw [div_pow, show (Real.sqrt (∑ i, Z x i)) ^ 4 = (∑ i, Z x i) ^ 2 by
      rw [show ∀ y : ℝ, y ^ 4 = (y ^ 2) ^ 2 by intro y; ring, Real.sq_sqrt hSum]]
    have h' : (∑ i, Z x i ^ 2) = ∑ i, (min |x i| T) ^ 8 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold Z
      ring
    rw [h'] at h
    refine (div_le_div_of_nonneg_right h (pow_nonneg hM.le 4)).trans_eq ?_
    change (M * _) / M ^ 4 = _
    field_simp [hM.ne']
  have hzI (i : Fin (n + 1)) : Integrable (fun x : X ↦ (min |x i| T) ^ 8) μ := by
    apply integrable_of_measurable_abs_le (by fun_prop) (M := T ^ 8)
    intro x
    have hh := le_min (abs_nonneg (x i)) hT
    rw [abs_of_nonneg (pow_nonneg hh 8)]
    exact pow_le_pow_left₀ hh (min_le_right _ _) _
  have hSumI : Integrable (fun x : X ↦ ∑ i, (min |x i| T) ^ 8) μ :=
    integrable_finsetSum _ (fun i _ ↦ hzI i)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ x : X, (∑ i, (min |x i| T) ^ 8) / M ^ 3 ∂μ := integral_mono hInt (hSumI.div_const _) hP
    _ = (∑ i : Fin (n + 1), ∫ x : X, (min |x i| T) ^ 8 ∂μ) / M ^ 3 := by
      rw [integral_div, integral_finsetSum _ (fun i _ ↦ hzI i)]
    _ ≤ (M * A) / M ^ 3 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hM.le _)
      calc
        _ ≤ ∑ _ : Fin (n + 1), A := Finset.sum_le_sum fun i _ ↦
          (integral_openPathFlat_clippedAbs_pow_le hq hq' hT i 8).trans_eq (by unfold A; ring)
        _ = _ := by simp [M, nsmul_eq_mul]
    _ = _ := by
      change (M * A) / M ^ 3 = A / M ^ 2
      field_simp [hM.ne']

end NHBandPoisson
