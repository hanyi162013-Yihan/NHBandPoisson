module

public import NHBandPoisson.CrossoverArcWeightedEulerBorder
public import NHBandPoisson.CrossoverArcCausalCutReversal

/-! The weighted Euler determinant in site/edge coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "S" => J⊕J
local notation "N" => Unit⊕Unit
local notation "I" => Fin (l+1) ×ₗ Fin 2

def crossoverArcWeightedEulerSiteBorder (r s δ : ℂ) (p q g : J→ℂ) : Matrix (S⊕N) (S⊕N) ℂ :=
  let h (i : J) := conj (g i)*p i
  let U := (-δ*r) • crossoverArcForwardCausalOuter g q
  let V := (-δ*s) • crossoverArcForwardCausalOuter (fun _ ↦ 1) h
  let B := Matrix.fromBlocks (1:M) U V (1:M)
  let P := crossoverPairedNormalColumns g (fun _ ↦ 1)
  let E : Matrix N S ℂ := Matrix.fromBlocks
    (Matrix.of (fun _ i ↦ -δ*h i):Matrix Unit J ℂ) 0 0 (Matrix.of (fun _ i ↦ -δ*q i):Matrix Unit J ℂ)
  Matrix.fromBlocks B P E 0

set_option maxHeartbeats 3000000 in
theorem det_crossoverArcWeightedEulerCausalBorder_eq_site (r s δ : ℂ) (p q g : ℕ→ℂ) :
    (crossoverArcWeightedEulerCausalBorder r s δ p q g (l+1)).det=
      (crossoverArcWeightedEulerSiteBorder r s δ (fun i : J ↦ p i.val) (fun i : J ↦ q i.val)
        (fun i : J ↦ g i.val)).det := by
  let f : N≃Fin 2 := ((Equiv.ofUnique Unit (Fin 1)).sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let k := (Equiv.prodUnique J Unit).symm
  let e : S≃I := (((k.sumCongr k).trans (Equiv.prodSumDistrib J Unit Unit).symm).trans
    ((Equiv.refl J).prodCongr f)).trans (toLex : (J×Fin 2)≃I)
  have h₀ (i : J) : ofLex (e (.inl i))=(i,0) := rfl
  have h₁ (i : J) : ofLex (e (.inr i))=(i,1) := rfl
  have hf₀ (i : Unit) : f (.inl i)=0 := rfl
  have hf₁ (i : Unit) : f (.inr i)=1 := rfl
  let η := e.sumCongr f
  rw [← Matrix.det_submatrix_equiv_self η _]
  congr 1
  have hTop : (1+crossoverArcCausalGridMark (l+1) g*crossoverArcCausalGridKernel (l+1)
      (fun j ↦ δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![conj (g j)*p j,q j]))).submatrix e e=
      Matrix.fromBlocks (1:M) ((-δ*r) • crossoverArcForwardCausalOuter (fun i : J ↦ g i.val) (fun i : J ↦ q i.val))
        ((-δ*s) • crossoverArcForwardCausalOuter (fun _ : J ↦ 1) (fun i : J ↦ conj (g i.val)*p i.val)) (1:M) := by
    ext (i|i) (j|j) <;>
      simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.diagonal_mul,crossoverArcCausalGridMark,
        crossoverArcCausalGridKernel,h₀,h₁,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
        crossoverArcForwardCausalOuter,crossoverStaircaseMinor,id_eq] <;>
      by_cases h : j < i <;>
      simp [h,Matrix.one_apply,e.injective.eq_iff,crossoverArcBipartiteCoupling] <;> ring
  have hP : (crossoverArcCausalGridMark (l+1) g*crossoverArcCausalGridStack (l+1) (fun _ ↦ 1)).submatrix e f=
      crossoverPairedNormalColumns (fun i : J ↦ g i.val) (fun _ ↦ 1) := by
    ext (i|i) (j|j) <;> simp [Matrix.submatrix_apply,Matrix.diagonal_mul,crossoverArcCausalGridMark,
      crossoverArcCausalGridStack,crossoverPairedNormalColumns,h₀,h₁,hf₀,hf₁]
    · change g i.val*(1:Matrix (Fin 2) (Fin 2) ℂ) 0 0=g i.val
      simp
    · change (1:Matrix (Fin 2) (Fin 2) ℂ) 1 1=1
      simp
  have hE : (crossoverArcCausalGridOutput (l+1) (fun j ↦ δ • Matrix.diagonal ![conj (g j)*p j,q j])).submatrix f e=
      Matrix.fromBlocks (Matrix.of (fun (_ : Unit) (i : J) ↦ -δ*(conj (g i.val)*p i.val))) 0 0
        (Matrix.of (fun (_ : Unit) (i : J) ↦ -δ*q i.val)) := by
    ext (i|i) (j|j) <;> simp [Matrix.submatrix_apply,crossoverArcCausalGridOutput,Matrix.smul_apply,
      smul_eq_mul,h₀,h₁,hf₀,hf₁,neg_mul]
  ext (i|i) (j|j)
  · exact congrFun (congrFun hTop i) j
  · exact congrFun (congrFun hP i) j
  · exact congrFun (congrFun hE i) j
  · rfl

end NHBandPoisson
