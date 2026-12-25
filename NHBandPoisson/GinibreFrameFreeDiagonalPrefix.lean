module

public import NHBandPoisson.GinibreFrameSuccessiveClosure
public import NHBandPoisson.GinibreFrameAdditiveClosure

/-! Every closing-row weight reads only the free diagonal prefixes. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameFreeDiagonalPrefix (x : Fin n → X) (b : I) (i : J) : ℝ :=
  ∑ t : Fin i.val, (x ⟨t.val,t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩).1 b/2

theorem ginibreFrameFreeDiagonalPrefix_eq_prefixBonds (x : Fin n → X) (b : I) (i : J) :
    ginibreFrameFreeDiagonalPrefix x b i =
      ∑ t ∈ prefixBonds i, (ginibreFrameAdditiveCloseCoordinates x t).1 b/2 := by
  unfold ginibreFrameFreeDiagonalPrefix
  apply Finset.sum_bij (fun t _ ↦ (⟨t.val,t.isLt.trans i.isLt⟩ : J))
  · intro t _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.isLt⟩
  · intro t _ u _ h
    exact Fin.ext (congrArg (fun j : J ↦ j.val) h)
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    exact ⟨⟨t.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
  · intro t _
    have ht := t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)
    have h : (⟨t.val,t.isLt.trans i.isLt⟩ : J)=(⟨t.val,ht⟩ : Fin n).castSucc := Fin.ext rfl
    rw [h,ginibreFrameAdditiveCloseCoordinates,Fin.snoc_castSucc]

theorem ginibreFrameClosingRowWeightExponent_eq_free
    (a : Fin n → ℝ) (x : Fin n → X) (i : J) (b : I) :
    ginibreFrameClosingRowWeightExponent a x i b =
      (∑ t : Fin i.val, a ⟨t.val,t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩/2) -
        ginibreFrameFreeDiagonalPrefix x b i := by
  unfold ginibreFrameClosingRowWeightExponent ginibreFrameFreeDiagonalPrefix
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    have ht := t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)
    have h : (⟨t.val,t.isLt.trans i.isLt⟩ : J)=(⟨t.val,ht⟩ : Fin n).castSucc := Fin.ext rfl
    unfold ginibreFramePrefix ginibreFrameClosingRowLogDiagonal
    rw [h]
    simp only [Fin.snoc_castSucc]
  · apply Finset.sum_congr rfl
    intro t _
    have ht := t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)
    have h : (⟨t.val,t.isLt.trans i.isLt⟩ : J)=(⟨t.val,ht⟩ : Fin n).castSucc := Fin.ext rfl
    unfold ginibreFramePrefix ginibreFrameCloseCoordinates
    rw [h]
    simp only [Fin.snoc_castSucc]

theorem ginibreFrameFreeDiagonalPrefix_assemble_castSucc
    (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → I → ℂ) (b : I) (i : J) :
    ginibreFrameFreeDiagonalPrefix (ginibreFrameRankAssemble x a z) b.castSucc i =
      ginibreFrameFreeDiagonalPrefix x b i := by
  unfold ginibreFrameFreeDiagonalPrefix
  apply Finset.sum_congr rfl
  intro t _
  let j : Fin n := ⟨t.val,t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
  have h := (hermitianLastCoordinateSplitEquiv k).apply_symm_apply (a j,(z j,x j))
  rw [hermitianLastCoordinateSplitEquiv_apply] at h
  exact congrArg (fun p : ℝ × ((I → ℂ) × X) ↦ p.2.2.1 b/2) h

theorem ginibreFrameFreeDiagonalPrefix_assemble_last
    (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → I → ℂ) (i : J) :
    ginibreFrameFreeDiagonalPrefix (ginibreFrameRankAssemble x a z) (Fin.last k) i =
      ∑ t : Fin i.val, a ⟨t.val,t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩/2 := by
  unfold ginibreFrameFreeDiagonalPrefix
  apply Finset.sum_congr rfl
  intro t _
  let j : Fin n := ⟨t.val,t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
  have h := (hermitianLastCoordinateSplitEquiv k).apply_symm_apply (a j,(z j,x j))
  rw [hermitianLastCoordinateSplitEquiv_apply] at h
  exact congrArg (fun p : ℝ × ((I → ℂ) × X) ↦ p.1/2) h

theorem ginibreFrameFreeDiagonalPrefix_successiveClosure (x : Fin n → X) (b : I) (i : J) :
    ginibreFrameFreeDiagonalPrefix (ginibreFrameSuccessiveClosure n k x).1 b i =
      ginibreFrameFreeDiagonalPrefix x b i := by
  unfold ginibreFrameFreeDiagonalPrefix
  apply Finset.sum_congr rfl
  intro t _
  rw [ginibreFrameSuccessiveClosure_diag]

def ginibreFrameFreeDiagonalPrefixLinear (b : I) (i : J) : (Fin n → X) →ₗ[ℝ] ℝ where
  toFun x := ginibreFrameFreeDiagonalPrefix x b i
  map_add' x y := by
    unfold ginibreFrameFreeDiagonalPrefix
    simp only [Pi.add_apply,Prod.fst_add,add_div,Finset.sum_add_distrib]
  map_smul' a x := by
    unfold ginibreFrameFreeDiagonalPrefix
    simp only [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (a*(x _).1 b)/2=a*((x _).1 b/2)
    ring

end NHBandPoisson
