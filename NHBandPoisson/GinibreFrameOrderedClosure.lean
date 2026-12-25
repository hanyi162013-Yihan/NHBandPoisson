module

public import NHBandPoisson.GinibreFrameRowClosure

/-! Closing the ordered product of lower triangular increments imposes their weighted row sums. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

private theorem list_ofFn_prod_castSucc {G : Type*} [Monoid G] {n : ℕ} (x : Fin (n+1) → G) :
    (List.ofFn x).prod=(List.ofFn (fun i : Fin n ↦ x i.castSucc)).prod*x (Fin.last n) := by
  rw [List.ofFn_succ',List.prod_concat]

def ginibreFramePrefix {T : Type*} {n : ℕ} (x : Fin n → T) (i : Fin n) : Fin i.val → T :=
  fun j ↦ x ⟨j.val,j.isLt.trans i.isLt⟩

variable {k n : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "V" => (I → ℂ)
local notation "J" => I ⊕ Fin 1

def ginibreFrameRowPrefixWeight (B : Fin n → U) (d : Fin n → ℝ) (i : Fin n) : M :=
  (Real.exp (∑ j, ginibreFramePrefix d i j):ℂ) • (((List.ofFn (ginibreFramePrefix B i)).prod)⁻¹ : U).val

theorem ginibreFrameRowPrefixWeight_castSucc (B : Fin (n+1) → U) (d : Fin (n+1) → ℝ) (i : Fin n) :
    ginibreFrameRowPrefixWeight B d i.castSucc =
      ginibreFrameRowPrefixWeight (fun j ↦ B j.castSucc) (fun j ↦ d j.castSucc) i := rfl

theorem ginibreFrameRowPrefixWeight_last (B : Fin (n+1) → U) (d : Fin (n+1) → ℝ) :
    ginibreFrameRowPrefixWeight B d (Fin.last n) =
      (Real.exp (∑ j : Fin n, d j.castSucc):ℂ) •
        (((List.ofFn (fun j : Fin n ↦ B j.castSucc)).prod)⁻¹ : U).val := rfl

theorem ginibreFrameRow_ordered_product (B : Fin n → U) (d : Fin n → ℝ) (η : Fin n → V) :
    (List.ofFn (fun i ↦ ginibreFrameRow (B i) (d i) (η i))).prod =
      ginibreFrameRow (List.ofFn B).prod (∑ i, d i)
        (∑ i, η i ᵥ* ginibreFrameRowPrefixWeight B d i) := by
  induction n with
  | zero => simp [ginibreFrameRow_one]
  | succ n ih =>
    rw [list_ofFn_prod_castSucc (fun i ↦ ginibreFrameRow (B i) (d i) (η i))]
    rw [ih (fun i ↦ B i.castSucc) (fun i ↦ d i.castSucc) (fun i ↦ η i.castSucc)]
    rw [ginibreFrameRow_mul,list_ofFn_prod_castSucc B,Fin.sum_univ_castSucc d,
      Fin.sum_univ_castSucc (fun i ↦ η i ᵥ* ginibreFrameRowPrefixWeight B d i)]
    simp only [ginibreFrameRowPrefixWeight_castSucc,ginibreFrameRowPrefixWeight_last,vecMul_smul]

theorem ginibreFrameRow_ordered_product_eq_one_iff (B : Fin n → U) (d : Fin n → ℝ) (η : Fin n → V) :
    (List.ofFn (fun i ↦ ginibreFrameRow (B i) (d i) (η i))).prod=1 ↔
      (List.ofFn B).prod=1 ∧ (∑ i, d i)=0 ∧
        (∑ i, η i ᵥ* ginibreFrameRowPrefixWeight B d i)=0 := by
  rw [ginibreFrameRow_ordered_product,ginibreFrameRow_eq_one_iff]

end NHBandPoisson
