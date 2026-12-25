module

public import NHBandPoisson.CrossoverArcCausalGridBorder

/-! The weighted output column inserts the arc weight twice in the
causal Euler readout, including sites where the weight vanishes. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

private theorem arcDet_one_add_of_strict {I : Type*} [Fintype I] [LinearOrder I]
    (K : Matrix I I ℂ) (hK : ∀ i j, i≤j → K i j=0) : (1+K).det=1 := by
  have h : (1+K).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [Matrix.add_apply,Matrix.one_apply_ne hij.ne,hK i j hij.le,add_zero]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp only [Matrix.add_apply,Matrix.one_apply_eq,hK _ _ le_rfl,add_zero,Finset.prod_const_one]

theorem det_crossoverCausalBorder_eq_of_intertwine {I N : Type*}
    [Fintype I] [LinearOrder I] [Fintype N] [DecidableEq N]
    (A B G : Matrix I I ℂ) (P : Matrix I N ℂ) (E : Matrix N I ℂ)
    (hA : ∀ i j, i≤j → A i j=0) (hB : ∀ i j, i≤j → B i j=0) (hG : A*G=G*B) :
    (Matrix.fromBlocks (1+A) (G*P) E 0).det=(Matrix.fromBlocks (1+B) P (E*G) 0).det := by
  have hUA : IsUnit (1+A).det := arcDet_one_add_of_strict A hA ▸ isUnit_one
  have hUB : IsUnit (1+B).det := arcDet_one_add_of_strict B hB ▸ isUnit_one
  have hGB : (1+A)*G=G*(1+B) := by rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hG]
  have hInv : (1+A)⁻¹*G=G*(1+B)⁻¹ := by
    calc
      _ = ((1+A)⁻¹*G)*((1+B)*(1+B)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hUB,Matrix.mul_one]
      _ = (1+A)⁻¹*(G*(1+B))*(1+B)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hGB,Matrix.nonsing_inv_mul_cancel_left _ _ hUA]
  have hPG : (1+A)⁻¹*(G*P)=G*((1+B)⁻¹*P) := by
    rw [← Matrix.mul_assoc,hInv,Matrix.mul_assoc]
  rw [crossoverCausalBorder_det A _ _ hA,crossoverCausalBorder_det B _ _ hB,
    Matrix.mul_assoc (-E),hPG,← Matrix.neg_mul E G]
  simp only [Matrix.mul_assoc]

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "I[" n "]" => (Fin n×ₗFin 2)

def crossoverArcCausalGridMark (n : ℕ) (g : ℕ→ℂ) : Matrix I[n] I[n] ℂ :=
  Matrix.diagonal (fun i ↦ if (ofLex i).2=0 then g (ofLex i).1.val else 1)

def crossoverArcWeightedEulerCausalBorder (r s δ : ℂ) (p q g : ℕ→ℂ) (n : ℕ) :
    Matrix (I[n]⊕Fin 2) (I[n]⊕Fin 2) ℂ :=
  let L (j : ℕ) : M := δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![conj (g j)*p j,q j])
  let E (j : ℕ) : M := δ • Matrix.diagonal ![conj (g j)*p j,q j]
  let G := crossoverArcCausalGridMark n g
  Matrix.fromBlocks (1+G*crossoverArcCausalGridKernel n L)
    (G*crossoverArcCausalGridStack n (fun _ ↦ 1)) (crossoverArcCausalGridOutput n E) 0

set_option maxHeartbeats 2700000 in
theorem det_crossoverArcWeightedEulerCausalBorder_eq (r s δ : ℂ) (p q g : ℕ→ℂ) (n : ℕ) :
    (crossoverArcWeightedEulerCausalBorder r s δ p q g n).det=
      (crossoverArcEulerCausalBorder r s δ (fun j ↦ (conj (g j)*g j)*p j) q n).det := by
  let p₀ (j : ℕ) := conj (g j)*p j
  let p₁ (j : ℕ) := (conj (g j)*g j)*p j
  let L (f : ℕ→ℂ) (j : ℕ) : M := δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![f j,q j])
  let E (f : ℕ→ℂ) (j : ℕ) : M := δ • Matrix.diagonal ![f j,q j]
  let G := crossoverArcCausalGridMark n g
  let A := G*crossoverArcCausalGridKernel n (L p₀)
  let B := crossoverArcCausalGridKernel n (L p₁)
  have hA (i j : I[n]) (hij : i≤j) : A i j=0 := by
    unfold A G crossoverArcCausalGridMark
    rw [Matrix.diagonal_mul,crossoverArcCausalGridKernel_strict _ i j hij,mul_zero]
  have hG : A*G=G*B := by
    ext i j
    simp only [A,B,G,crossoverArcCausalGridMark,Matrix.mul_diagonal,Matrix.diagonal_mul,
      crossoverArcCausalGridKernel]
    by_cases h : (ofLex j).1 < (ofLex i).1
    · simp only [ite_eq_left h]
      simp only [L,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal]
      generalize (ofLex i).2=ii
      generalize (ofLex j).2=jj
      fin_cases ii <;> fin_cases jj <;>
        simp [p₀,p₁,crossoverArcBipartiteCoupling] <;> ring
    · simp [h]
  have hE : crossoverArcCausalGridOutput n (E p₀)*G=crossoverArcCausalGridOutput n (E p₁) := by
    ext k j
    simp only [G,crossoverArcCausalGridMark,Matrix.mul_diagonal,crossoverArcCausalGridOutput]
    generalize (ofLex j).2=jj
    fin_cases k <;> fin_cases jj <;> simp [E,p₀,p₁,Matrix.smul_apply,smul_eq_mul] <;> ring
  have h := det_crossoverCausalBorder_eq_of_intertwine A B G
    (crossoverArcCausalGridStack n (fun _ ↦ 1)) (crossoverArcCausalGridOutput n (E p₀)) hA
    (crossoverArcCausalGridKernel_strict (L p₁)) hG
  rw [hE] at h
  exact h

end NHBandPoisson
