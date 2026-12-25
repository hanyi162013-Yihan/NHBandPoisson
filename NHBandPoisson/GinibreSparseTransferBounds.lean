module

public import NHBandPoisson.SchurFlagDeterminantBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Row sparsity controls a residual multiplied by a bounded transfer.
A column-sum bound on the inverse controls the resulting trace. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "M" => Matrix I I ℂ

theorem sq_norm_ginibreSparse_mul_apply_le (A V : M) (s : ℕ)
    (hS : ∀ i : I, ((Finset.univ : Finset I).filter (fun j ↦ A i j ≠ 0)).card ≤ s)
    {B : ℝ} (_hB : 0 ≤ B) (hV : ∀ i j, ‖V i j‖ ≤ B) (i j : I) :
    ‖(A*V) i j‖^2 ≤ (s:ℝ)*B^2*∑ a : I, ‖A i a‖^2 := by
  classical
  let K := (Finset.univ : Finset I).filter (fun a ↦ A i a ≠ 0)
  have hEq : (A*V) i j = ∑ a ∈ K, A i a*V a j := by
    rw [Matrix.mul_apply,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : A i a=0 <;> simp [h]
  have hN : ‖(A*V) i j‖ ≤ ∑ a ∈ K, ‖A i a‖*‖V a j‖ := by
    rw [hEq]
    simpa only [norm_mul] using norm_sum_le K (fun a ↦ A i a*V a j)
  have hKs : (K.card:ℝ) ≤ s := by exact_mod_cast hS i
  have hA : (∑ a ∈ K, ‖A i a‖^2) ≤ ∑ a : I, ‖A i a‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hD : (∑ a ∈ K, ‖V a j‖^2) ≤ (s:ℝ)*B^2 := by
    calc
      _ ≤ ∑ _a ∈ K, B^2 := Finset.sum_le_sum fun a _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hV a j) _
      _ = (K.card:ℝ)*B^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKs (sq_nonneg _)
  calc
    _ ≤ (∑ a ∈ K, ‖A i a‖*‖V a j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hN _
    _ ≤ (∑ a ∈ K, ‖A i a‖^2)*(∑ a ∈ K, ‖V a j‖^2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ a : I, ‖A i a‖^2)*((s:ℝ)*B^2) := by gcongr
    _ = _ := by ring

theorem trace_re_ginibreSparse_mul_energy_le (A V : M) (s : ℕ)
    (hS : ∀ i : I, ((Finset.univ : Finset I).filter (fun j ↦ A i j ≠ 0)).card ≤ s)
    {B : ℝ} (hB : 0 ≤ B) (hV : ∀ i j, ‖V i j‖ ≤ B) :
    ((A*V)ᴴ*(A*V)).trace.re ≤ (Fintype.card I:ℝ)*(s:ℝ)*B^2*(Aᴴ*A).trace.re := by
  simp only [trace_re_conjTranspose_mul_eq_sum_directionLengthSq,directionLengthSq]
  calc
    _ ≤ ∑ i : I, ∑ _j : I, (s:ℝ)*B^2*∑ a : I, ‖A i a‖^2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        sq_norm_ginibreSparse_mul_apply_le A V s hS hB hV i j
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← Finset.mul_sum]

theorem sq_norm_trace_ginibreSparse_mul_le (A V K : M) (s : ℕ)
    (hS : ∀ i : I, ((Finset.univ : Finset I).filter (fun j ↦ A i j ≠ 0)).card ≤ s)
    {B C : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C) (hV : ∀ i j, ‖V i j‖ ≤ B)
    (hCol : ∀ j, (∑ i : I, ‖K i j‖) ≤ C) :
    ‖(K*(A*V)).trace‖^2 ≤ (Fintype.card I:ℝ)*(s:ℝ)*B^2*C^2*(Aᴴ*A).trace.re := by
  let u (i : I) := Real.sqrt (∑ a : I, ‖A i a‖^2)
  let D := Real.sqrt (s:ℝ)*B
  have hD : 0 ≤ D := by unfold D; positivity
  have hU (i : I) : 0 ≤ u i := Real.sqrt_nonneg _
  have hUsq (i : I) : (u i)^2 = ∑ a : I, ‖A i a‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hBound (i j : I) : ‖(A*V) i j‖ ≤ D*u i := by
    have h := sq_norm_ginibreSparse_mul_apply_le A V s hS hB hV i j
    have he : (D*u i)^2 = (s:ℝ)*B^2*∑ a : I, ‖A i a‖^2 := by
      rw [mul_pow,hUsq]
      unfold D
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact le_of_sq_le_sq (h.trans_eq he.symm) (mul_nonneg hD (hU i))
  have hT : ‖(K*(A*V)).trace‖ ≤ (C*D)*∑ i : I, u i := by
    rw [Matrix.trace]
    simp only [Matrix.diag]
    calc
      _ ≤ ∑ i : I, ∑ j : I, ‖K i j‖*‖(A*V) j i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [show (K*(A*V)) i i = ∑ j, K i j*(A*V) j i from Matrix.mul_apply]
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun j ↦ K i j*(A*V) j i)
      _ ≤ ∑ i : I, ∑ j : I, ‖K i j‖*(D*u j) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hBound j i) (norm_nonneg _)
      _ = ∑ j : I, (∑ i : I, ‖K i j‖)*(D*u j) := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ ≤ ∑ j : I, C*(D*u j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hCol j) (mul_nonneg hD (hU j))
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hSum : (∑ i : I, u i)^2 ≤ (Fintype.card I:ℝ)*∑ i : I, (u i)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ ↦ (1:ℝ)) u
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] using h
  calc
    _ ≤ ((C*D)*∑ i : I, u i)^2 := pow_le_pow_left₀ (norm_nonneg _) hT 2
    _ = (C*D)^2*(∑ i : I, u i)^2 := mul_pow _ _ _
    _ ≤ (C*D)^2*((Fintype.card I:ℝ)*∑ i : I, (u i)^2) :=
      mul_le_mul_of_nonneg_left hSum (sq_nonneg _)
    _ = _ := by
      simp only [hUsq,trace_re_conjTranspose_mul_eq_sum_directionLengthSq,directionLengthSq,D,mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

end NHBandPoisson
