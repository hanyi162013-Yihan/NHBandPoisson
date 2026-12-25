module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A contractive banded Neumann expansion yields an entrywise geometric bound. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def ginibreBandedWithin (d : I → I → ℕ) (r : ℕ) (A : M) : Prop :=
  ∀ i j, r<d i j → A i j=0

theorem ginibreBandedWithin_mul {d : I → I → ℕ}
    (hTri : ∀ i j k, d i k≤d i j+d j k) {r s : ℕ} {A B : M}
    (hA : ginibreBandedWithin d r A) (hB : ginibreBandedWithin d s B) :
    ginibreBandedWithin d (r+s) (A*B) := by
  intro i k hik
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : r<d i j
  · rw [hA i j hi,zero_mul]
  · have hj : s<d j k := by have h := hTri i j k; omega
    rw [hB j k hj,mul_zero]

theorem ginibreBandedWithin_pow {d : I → I → ℕ} (h0 : ∀ i, d i i=0)
    (hTri : ∀ i j k, d i k≤d i j+d j k) {r : ℕ} {A : M}
    (hA : ginibreBandedWithin d r A) (m : ℕ) :
    ginibreBandedWithin d (m*r) (A^m) := by
  induction m with
  | zero =>
    intro i j hij
    have h : i≠j := by
      intro he
      subst j
      rw [h0] at hij
      omega
    simp [Matrix.one_apply,h]
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ginibreBandedWithin_mul hTri ih hA

theorem norm_entry_le_ginibreL2OperatorNorm (A : M) (i j : I) : ‖A i j‖≤‖A‖ := by
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 (Pi.single j 1)
  let y : EuclideanSpace ℂ I := WithLp.toLp 2 (A *ᵥ Pi.single j 1)
  have hx : ‖x‖=1 := by simp [x]
  have h := Matrix.l2_opNorm_mulVec A x
  change ‖y‖≤‖A‖*‖x‖ at h
  have hi : ‖y i‖≤‖y‖ := PiLp.norm_apply_le y i
  rw [hx,mul_one] at h
  have he : y i=A i j := by
    change (A *ᵥ Pi.single j 1) i=A i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [he] at hi
  exact hi.trans h

theorem norm_ginibreNeumannInverse_le [Nonempty I] (T : M) {ρ : ℝ} (hρ : ρ<1) (hT : ‖T‖≤ρ) :
    ‖((1:M)-T)⁻¹‖≤(1-ρ)⁻¹ := by
  have h := hT.trans_lt hρ
  rw [Matrix.nonsing_inv_eq_ringInverse,NormedRing.inverse_one_sub T h]
  change ‖∑' n : ℕ, T^n‖≤_
  have hN : ‖∑' n : ℕ, T^n‖≤(1-‖T‖)⁻¹ := by
    simpa only [norm_one,sub_self,zero_add] using tsum_geometric_le_of_norm_lt_one T h
  exact hN.trans
    ((inv_le_inv₀ (sub_pos.mpr h) (sub_pos.mpr hρ)).mpr (sub_le_sub_left hT _))

theorem norm_entry_ginibreBandedNeumannInverse_mul_le
    {d : I → I → ℕ} (h0 : ∀ i, d i i=0)
    (hTri : ∀ i j k, d i k≤d i j+d j k) {r s : ℕ} {T B : M}
    (hTb : ginibreBandedWithin d r T) (hBb : ginibreBandedWithin d s B)
    {ρ : ℝ} (hρ : ρ<1) (hT : ‖T‖≤ρ) (i j : I) (k : ℕ)
    (hCut : ∀ m<k, m*r+s<d i j) :
    ‖(((1:M)-T)⁻¹*B) i j‖≤ρ^k*(1-ρ)⁻¹*‖B‖ := by
  let : Nonempty I := ⟨i⟩
  have hρ₀ : 0≤ρ := (norm_nonneg _).trans hT
  have he : ((1:M)-T)⁻¹=(∑ m ∈ Finset.range k, T^m)+T^k*((1:M)-T)⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using
      (NormedRing.inverse_one_sub_nth_order' k (hT.trans_lt hρ))
  have hZero : (∑ m ∈ Finset.range k, (T^m*B) i j)=0 := by
    apply Finset.sum_eq_zero
    intro m hm
    exact ginibreBandedWithin_mul hTri (ginibreBandedWithin_pow h0 hTri hTb m) hBb
      i j (hCut m (Finset.mem_range.mp hm))
  rw [he,Matrix.add_mul,Finset.sum_mul,Matrix.add_apply,Matrix.sum_apply,hZero,zero_add]
  have hPow : ‖T^k‖≤ρ^k := (norm_pow_le T k).trans (pow_le_pow_left₀ (norm_nonneg _) hT _)
  calc
    _ ≤ ‖(T^k*((1:M)-T)⁻¹)*B‖ := norm_entry_le_ginibreL2OperatorNorm _ _ _
    _ ≤ ‖T^k*((1:M)-T)⁻¹‖*‖B‖ := norm_mul_le _ _
    _ ≤ (‖T^k‖*‖((1:M)-T)⁻¹‖)*‖B‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hPow (norm_ginibreNeumannInverse_le T hρ hT)
        (norm_nonneg _) (pow_nonneg hρ₀ _)) (norm_nonneg _)

end NHBandPoisson
