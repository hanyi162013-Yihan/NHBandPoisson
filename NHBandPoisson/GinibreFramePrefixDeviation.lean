module

public import NHBandPoisson.GinibreFrameActualPrefix
public import Mathlib.MeasureTheory.Order.Lattice

/-! The maximum entry deviation of the prefix and its inverse is
measurable and obeys the same finite-rank bordering bound at every site. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped NNReal

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "M" => Matrix D D ℂ
local notation "U" => (GinibreHermitianComponent k → RingIncrements (n+1))

def ginibreFrameActualPrefixDeviation (x : U) : ℝ :=
  (Finset.univ.sup fun p : I × D × D ↦
    max ‖((ginibreFrameActualTangentPrefix x p.1).val-1) p.2.1 p.2.2‖₊
      ‖(((ginibreFrameActualTangentPrefix x p.1)⁻¹ : Mˣ).val-1) p.2.1 p.2.2‖₊ : ℝ≥0)

theorem ginibreFrameActualPrefixDeviation_nonneg (x : U) :
    0≤ginibreFrameActualPrefixDeviation x := NNReal.coe_nonneg _

theorem norm_ginibreFrameActualPrefix_sub_one_le (x : U) (i : I) (a b : D) :
    ‖((ginibreFrameActualTangentPrefix x i).val-1) a b‖≤ginibreFrameActualPrefixDeviation x := by
  unfold ginibreFrameActualPrefixDeviation
  have h := Finset.le_sup
    (f:=fun p : I × D × D ↦
      max ‖((ginibreFrameActualTangentPrefix x p.1).val-1) p.2.1 p.2.2‖₊
        ‖(((ginibreFrameActualTangentPrefix x p.1)⁻¹ : Mˣ).val-1) p.2.1 p.2.2‖₊)
    (Finset.mem_univ (i,a,b))
  exact_mod_cast (le_max_left _ _).trans h

theorem norm_ginibreFrameActualPrefix_inv_sub_one_le (x : U) (i : I) (a b : D) :
    ‖(((ginibreFrameActualTangentPrefix x i)⁻¹ : Mˣ).val-1) a b‖≤ginibreFrameActualPrefixDeviation x := by
  unfold ginibreFrameActualPrefixDeviation
  have h := Finset.le_sup
    (f:=fun p : I × D × D ↦
      max ‖((ginibreFrameActualTangentPrefix x p.1).val-1) p.2.1 p.2.2‖₊
        ‖(((ginibreFrameActualTangentPrefix x p.1)⁻¹ : Mˣ).val-1) p.2.1 p.2.2‖₊)
    (Finset.mem_univ (i,a,b))
  exact_mod_cast (le_max_right _ _).trans h

theorem ginibreFrameActualPrefixDeviation_le (x : U) {A : ℝ} (hA : 0≤A)
    (h : ∀ i a b, ‖((ginibreFrameActualTangentPrefix x i).val-1) a b‖≤A)
    (hInv : ∀ i a b, ‖(((ginibreFrameActualTangentPrefix x i)⁻¹ : Mˣ).val-1) a b‖≤A) :
    ginibreFrameActualPrefixDeviation x≤A := by
  rw [← Real.coe_toNNReal A hA]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro p _
  apply max_le
  · apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hA]
    exact h p.1 p.2.1 p.2.2
  · apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hA]
    exact hInv p.1 p.2.1 p.2.2

set_option maxHeartbeats 2600000 in
theorem measurable_ginibreFrameActualPrefixDeviation :
    Measurable (ginibreFrameActualPrefixDeviation (k:=k) (n:=n)) := by
  let f (p : I × D × D) (x : U) :=
    max ‖((ginibreFrameActualTangentPrefix x p.1).val-1) p.2.1 p.2.2‖₊
      ‖(((ginibreFrameActualTangentPrefix x p.1)⁻¹ : Mˣ).val-1) p.2.1 p.2.2‖₊
  have hF (p : I × D × D) : Measurable (f p) := by
    have h₁ : Measurable (fun x : U ↦ ((ginibreFrameActualTangentPrefix x p.1).val-1) p.2.1 p.2.2) :=
      ((measurable_ginibreFrameActualTangentPrefix_val p.1).eval_matrix).sub_const _
    have h₂ : Measurable (fun x : U ↦ (((ginibreFrameActualTangentPrefix x p.1)⁻¹ : Mˣ).val-1) p.2.1 p.2.2) :=
      ((measurable_ginibreFrameActualTangentPrefix_inv_val p.1).eval_matrix).sub_const _
    exact (continuous_nnnorm.measurable.comp h₁).sup (continuous_nnnorm.measurable.comp h₂)
  have hS (s : Finset (I × D × D)) : Measurable (fun x : U ↦ s.sup (fun p ↦ f p x)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact measurable_const
    | insert p s _ ih => simp only [Finset.sup_insert]; exact (hF p).sup ih
  exact NNReal.continuous_coe.measurable.comp (hS Finset.univ)

end

set_option maxHeartbeats 5000000 in
theorem ginibreFrameActualPrefixDeviation_succ_le {k n : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) {D B : ℝ}
    (hD : 0≤D) (hB : 0≤B) :
    let y := ginibreTangentRowSplit k n x
    let X := ginibreTangentFrozenLeadingComponents y.1
    let a := fun j : Fin n ↦ ginibreTangentFrozenDiagonal y.1 j.castSucc
    let E := ginibreTangentFrozenClosingWeight y.1
    let η := ginibreTangentConjugateShearRow y.2
    let c := ginibreFrameRowMeanShift E η
    (∀ i : Fin (n+1), |∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j| ≤ D) →
    (∀ (i : Fin (n+1)) (b : Fin k),
      ‖∑ j, ginibreFramePrefix (fun t ↦ ((η t+c) ᵥ* E t) b) i j‖≤B) →
    let A := ginibreFrameActualPrefixDeviation X
    ginibreFrameActualPrefixDeviation x≤A+D*Real.exp D+((k:ℝ)*(1+A)+Real.exp D)*B := by
  intro y X a E η c hd hRow A
  let S := Fin k ⊕ Fin 1
  let J := Fin (k+1)
  let e : S ≃ J := finSumFinEquiv
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let d (i : Fin (n+1)) := ∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j
  let u (i : Fin (n+1)) := ∑ j, ginibreFramePrefix (fun t ↦ (η t+c) ᵥ* E t) i j
  let H (i : Fin (n+1)) := ginibreFrameActualTangentPrefix X i
  let h (i : Fin (n+1)) := ginibreFrameActualTangentPrefix x i
  have hA : 0≤A := ginibreFrameActualPrefixDeviation_nonneg X
  have hEq (i : Fin (n+1)) : R (h i).val=ginibreFrameRow (H i) (d i) (u i) :=
    ginibreFrameActualTangentPrefix_eq_row x i
  have hInv (i : Fin (n+1)) : R ((h i)⁻¹ : (Matrix J J ℂ)ˣ).val =
      (ginibreFrameRow (H i) (d i) (u i))⁻¹ := by
    rw [← hEq]
    symm
    apply Matrix.inv_eq_left_inv
    rw [← map_mul]
    simp
  have hu (i : Fin (n+1)) (j : Fin k) : ‖u i j‖≤B := by
    unfold u
    rw [Finset.sum_apply]
    exact hRow i j
  have hEntry (i : Fin (n+1)) (j l : Fin k) :
      ‖((H i).val-1) j l‖≤A := norm_ginibreFrameActualPrefix_sub_one_le X i j l
  have hEntryInv (i : Fin (n+1)) (j l : Fin k) :
      ‖(((H i)⁻¹ : (Matrix (Fin k) (Fin k) ℂ)ˣ).val-1) j l‖≤A :=
    norm_ginibreFrameActualPrefix_inv_sub_one_le X i j l
  have hBase : 0≤A+D*Real.exp D+((k:ℝ)*(1+A)+Real.exp D)*B := by positivity
  apply ginibreFrameActualPrefixDeviation_le x hBase
  · intro i j l
    have he : R ((h i).val-1) = ginibreFrameRow (H i) (d i) (u i)-1 := by
      rw [map_sub,map_one,hEq]
    have hPoint := congrArg (fun M : Matrix S S ℂ ↦ M (e.symm j) (e.symm l)) he
    change ((h i).val-1) (e (e.symm j)) (e (e.symm l)) = _ at hPoint
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hPoint
    rw [hPoint]
    exact (norm_ginibreFrameRow_sub_one_entry_le (H i) (u i) hA hB hD (hd i) (hEntry i)
      (hu i) (e.symm j) (e.symm l)).trans (by nlinarith only [mul_nonneg (Real.exp_nonneg D) hB])
  · intro i j l
    have he : R (((h i)⁻¹ : (Matrix J J ℂ)ˣ).val-1) =
        (ginibreFrameRow (H i) (d i) (u i))⁻¹-1 := by
      rw [map_sub,map_one,hInv]
    have hPoint := congrArg (fun M : Matrix S S ℂ ↦ M (e.symm j) (e.symm l)) he
    change (((h i)⁻¹ : (Matrix J J ℂ)ˣ).val-1) (e (e.symm j)) (e (e.symm l)) = _ at hPoint
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hPoint
    rw [hPoint]
    exact (norm_ginibreFrameRow_inverse_sub_one_entry_le (H i) (u i) hA hB hD (hd i) (hEntryInv i)
      (hu i) (e.symm j) (e.symm l)).trans
        (by nlinarith only [show 0≤(k:ℝ)*(1+A)*B by positivity])

end NHBandPoisson
