module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The cut-cycle Volterra operator recovers the field up to its initial value. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {J K R : Type*} [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]
local notation "M" => Matrix J J R
local notation "V" => Matrix J K R

def ginibreVolterraApply (H : ℕ → M) (b : ℕ → V) (s : ℕ) : V :=
  (H s)ᴴ*∑ e ∈ Finset.range s, (H e)⁻¹ᴴ*b e

def ginibreCutEdgeDifference (H : ℕ → M) (w : ℕ → V) (i : ℕ) : V :=
  (H i)ᴴ*((H (i+1))⁻¹ᴴ*w (i+1))-w i

theorem ginibreVolterraApply_difference (H : ℕ → M) (w : ℕ → V) (s : ℕ)
    (hH : ∀ i≤s, IsUnit (H i).det) :
    ginibreVolterraApply H (ginibreCutEdgeDifference H w) s =
      w s-(H s)ᴴ*((H 0)⁻¹ᴴ*w 0) := by
  let x (i : ℕ) := (H i)⁻¹ᴴ*w i
  have hL (i : ℕ) (hi : i≤s) : (H i)⁻¹ᴴ*(H i)ᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv _ (hH i hi),Matrix.conjTranspose_one]
  have hR : (H s)ᴴ*(H s)⁻¹ᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ (hH s le_rfl),Matrix.conjTranspose_one]
  have hStep (i : ℕ) (hi : i<s) :
      (H i)⁻¹ᴴ*ginibreCutEdgeDifference H w i=x (i+1)-x i := by
    unfold ginibreCutEdgeDifference
    rw [Matrix.mul_sub,← Matrix.mul_assoc (H i)⁻¹ᴴ (H i)ᴴ, hL _ hi.le,Matrix.one_mul]
  have hSum (n : ℕ) : (∑ e ∈ Finset.range n, (x (e+1)-x e))=x n-x 0 := by
    induction n with
    | zero => simp
    | succ n hn => rw [Finset.sum_range_succ,hn]; abel
  have hAll : (∑ e ∈ Finset.range s, (H e)⁻¹ᴴ*ginibreCutEdgeDifference H w e)=x s-x 0 := by
    calc
      _ = (∑ e ∈ Finset.range s, (x (e+1)-x e)) :=
        Finset.sum_congr rfl fun e he ↦ hStep e (Finset.mem_range.mp he)
      _ = _ := hSum s
  unfold ginibreVolterraApply
  rw [hAll,Matrix.mul_sub]
  change (H s)ᴴ*((H s)⁻¹ᴴ*w s)-(H s)ᴴ*x 0=w s-(H s)ᴴ*x 0
  rw [← Matrix.mul_assoc (H s)ᴴ (H s)⁻¹ᴴ,hR,Matrix.one_mul]

end NHBandPoisson
