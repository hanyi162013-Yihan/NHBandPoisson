module

public import NHBandPoisson.GinibreOrderedIntervalList

/-! The shear of a triangular interval product is the weighted sum
over the interval, normalized by the weight at its left endpoint. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {L k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin L
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "V" => (I → ℂ)

def ginibreFrameRowPrefixWeightInverse (B : J → U) (d : J → ℝ) (i : J) : M :=
  (Real.exp (-(∑ j, ginibreFramePrefix d i j)):ℂ) •
    ((List.ofFn (ginibreFramePrefix B i)).prod:U).val

theorem ofFn_ginibreIntervalSlice_prefix {X : Type*} (x : J → X)
    {l r : ℕ} (hr : r≤L) (i : Fin (r-l)) :
    List.ofFn (ginibreFramePrefix (ginibreIntervalSlice x l r hr) i) =
      List.ofFn (ginibreIntervalSlice x l (l+i.val) (ginibreIntervalSite hr i).isLt.le) := by
  rw [ginibreIntervalSlice_prefix]
  exact (List.ofFn_congr (by omega : l+i.val-l=i.val)
    (ginibreIntervalSlice x l (l+i.val) (ginibreIntervalSite hr i).isLt.le)).symm

theorem ginibreFrameRowPrefixWeight_mul_cutInverse (B : J → U) (d : J → ℝ)
    {l r : ℕ} (hL : l<L) (hr : r≤L) (i : Fin (r-l)) :
    ginibreFrameRowPrefixWeight B d (ginibreIntervalSite hr i)*
      ginibreFrameRowPrefixWeightInverse B d ⟨l,hL⟩ =
        ginibreFrameRowPrefixWeight (ginibreIntervalSlice B l r hr)
          (ginibreIntervalSlice d l r hr) i := by
  let a : J := ⟨l,hL⟩
  let b : J := ginibreIntervalSite hr i
  let P := (List.ofFn (ginibreFramePrefix B a)).prod
  let Q := (List.ofFn (ginibreFramePrefix (ginibreIntervalSlice B l r hr) i)).prod
  let T := (List.ofFn (ginibreFramePrefix B b)).prod
  let D := ∑ j, ginibreFramePrefix d a j
  let E := ∑ j, ginibreFramePrefix (ginibreIntervalSlice d l r hr) i j
  let F := ∑ j, ginibreFramePrefix d b j
  have hab : l≤l+i.val := Nat.le_add_right _ _
  have hP : P*Q=T := by
    unfold P Q T
    rw [ofFn_ginibreIntervalSlice_prefix,
      ← ginibreIntervalSlice_zero_eq_prefix B a,← ginibreIntervalSlice_zero_eq_prefix B b]
    exact prod_ginibreIntervalSlice_mul B (Nat.zero_le l) hab b.isLt.le
  have hD : D+E=F := by
    unfold D E F
    rw [← List.sum_ofFn,← List.sum_ofFn,← List.sum_ofFn,ofFn_ginibreIntervalSlice_prefix,
      ← ginibreIntervalSlice_zero_eq_prefix d a,← ginibreIntervalSlice_zero_eq_prefix d b,
      ← List.sum_append,list_ginibreIntervalSlice_append d (Nat.zero_le l) hab b.isLt.le]
    rfl
  change ((Real.exp F:ℂ) • (T⁻¹:U).val)*((Real.exp (-D):ℂ) • P.val) =
    (Real.exp E:ℂ) • (Q⁻¹:U).val
  have hMul : (((P*Q)⁻¹:U).val)*P.val=(Q⁻¹:U).val := by
    change ((((P*Q)⁻¹:U)*P):U).val=_
    rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← hP,hMul,← Complex.ofReal_mul,
    ← Real.exp_add,← hD]
  rw [show D+E+-D=E by ring]

theorem ginibreFrameRow_interval_ordered_product (B : J → U) (d : J → ℝ) (η : J → V)
    {l r : ℕ} (hL : l<L) (hr : r≤L) :
    (List.ofFn (ginibreIntervalSlice (fun i ↦ ginibreFrameRow (B i) (d i) (η i)) l r hr)).prod =
      ginibreFrameRow (List.ofFn (ginibreIntervalSlice B l r hr)).prod
        (∑ i, ginibreIntervalSlice d l r hr i)
        ((∑ i : Fin (r-l), η (ginibreIntervalSite hr i) ᵥ*
          ginibreFrameRowPrefixWeight B d (ginibreIntervalSite hr i)) ᵥ*
            ginibreFrameRowPrefixWeightInverse B d ⟨l,hL⟩) := by
  change (List.ofFn (fun i ↦ ginibreFrameRow (ginibreIntervalSlice B l r hr i)
    (ginibreIntervalSlice d l r hr i) (ginibreIntervalSlice η l r hr i))).prod=_
  rw [ginibreFrameRow_ordered_product]
  simp only [sum_vecMul,vecMul_vecMul,ginibreFrameRowPrefixWeight_mul_cutInverse B d hL hr]
  rfl

end NHBandPoisson
