module

public import NHBandPoisson.KernelTransferReference
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Entrywise accumulation of the transfer commutator error on a good run. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def transferCommutator (K A : Matrix I I ℝ) : Matrix I I ℝ := K * A - A * K

/-- A transfer factor with its directional derivative and the proposed
entrywise relative error at a fixed point. -/
structure TransferFactor (I : Type*) where
  matrix : Matrix I I ℝ
  derivative : Matrix I I ℝ
  relativeError : ℝ

def transferProduct (rows : List (TransferFactor I)) : Matrix I I ℝ :=
  (rows.map TransferFactor.matrix).prod

def transferProductVariation : List (TransferFactor I) → Matrix I I ℝ
  | [] => 0
  | r :: rows => r.derivative * transferProduct rows + r.matrix * transferProductVariation rows

theorem transferProduct_cons (r : TransferFactor I) (rows : List (TransferFactor I)) :
    transferProduct (r :: rows) = r.matrix * transferProduct rows := rfl

theorem transferProductVariation_sub_commutator_cons (K : Matrix I I ℝ)
    (r : TransferFactor I) (rows : List (TransferFactor I)) :
    transferProductVariation (r :: rows) - transferCommutator K (transferProduct (r :: rows)) =
        (r.derivative - transferCommutator K r.matrix) * transferProduct rows +
          r.matrix * (transferProductVariation rows - transferCommutator K (transferProduct rows)) := by
  rw [transferProductVariation, transferProduct_cons]
  unfold transferCommutator
  noncomm_ring

theorem transferProduct_apply_nonneg (rows : List (TransferFactor I))
    (h : ∀ r ∈ rows, ∀ i j, 0 ≤ r.matrix i j) (i j : I) :
    0 ≤ transferProduct rows i j := by
  induction rows generalizing i j with
  | nil =>
    change 0 ≤ (1 : Matrix I I ℝ) i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons r rows ih =>
    rw [transferProduct_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h r (by simp) i k)
      (ih (fun s hs ↦ h s (List.mem_cons_of_mem _ hs)) k j)

omit [DecidableEq I] in
theorem abs_transferProduct_mul_apply_le (A B M N : Matrix I I ℝ)
    (a b : ℝ) (ha : ∀ i j, |A i j| ≤ a * M i j) (hb : ∀ i j, |B i j| ≤ b * N i j)
    (i j : I) : |(A * B) i j| ≤ (a * b) * (M * N) i j := by
  simp only [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (a * M i k) * (b * N k j) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- In a product the commutator errors add entrywise in relative size. This
bound also allows zero entries in individual factors. -/
theorem abs_transferProductVariation_sub_commutator_le (K : Matrix I I ℝ)
    (rows : List (TransferFactor I))
    (h : ∀ r ∈ rows, ∀ i j, 0 ≤ r.matrix i j)
    (herror : ∀ r ∈ rows, ∀ i j,
      |(r.derivative - transferCommutator K r.matrix) i j| ≤ r.relativeError * r.matrix i j)
    (i j : I) :
    |(transferProductVariation rows - transferCommutator K (transferProduct rows)) i j| ≤
      (rows.map TransferFactor.relativeError).sum * transferProduct rows i j := by
  induction rows generalizing i j with
  | nil => simp [transferProductVariation, transferProduct, transferCommutator]
  | cons r rows ih =>
    let M := transferProduct rows
    let E := r.derivative - transferCommutator K r.matrix
    let D := transferProductVariation rows - transferCommutator K M
    let b := (rows.map TransferFactor.relativeError).sum
    have hM k l : 0 ≤ M k l :=
      transferProduct_apply_nonneg rows (fun s hs ↦ h s (List.mem_cons_of_mem _ hs)) k l
    have h0 k l : |M k l| ≤ 1 * M k l := by rw [abs_of_nonneg (hM k l), one_mul]
    have h1 k l : |r.matrix k l| ≤ 1 * r.matrix k l := by
      rw [abs_of_nonneg (h r (List.mem_cons_self ..) k l), one_mul]
    have hE k l : |E k l| ≤ r.relativeError * r.matrix k l := herror r (List.mem_cons_self ..) k l
    have hD k l : |D k l| ≤ b * M k l :=
      ih (fun s hs ↦ h s (List.mem_cons_of_mem _ hs))
        (fun s hs ↦ herror s (List.mem_cons_of_mem _ hs)) k l
    have h₁ := abs_transferProduct_mul_apply_le E M r.matrix M r.relativeError 1 hE h0 i j
    have h₂ := abs_transferProduct_mul_apply_le r.matrix D r.matrix M 1 b h1 hD i j
    rw [transferProductVariation_sub_commutator_cons, transferProduct_cons]
    change |(E * M) i j + (r.matrix * D) i j| ≤ (r.relativeError + b) * (r.matrix * M) i j
    exact (abs_add_le _ _).trans (by
      simpa only [mul_one, one_mul, add_mul] using add_le_add h₁ h₂)

end NHBandPoisson
