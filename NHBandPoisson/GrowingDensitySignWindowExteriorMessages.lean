module

public import NHBandPoisson.GrowingDensityFiniteSignWindowPerron

/-! The matrix products outside the padded window act only through
two endpoint messages in the central pair expectation. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace NHBandPoisson

local notation "SignMatrix" => Matrix (Fin 2) (Fin 2) ℝ

def growingDensitySignTransferWithObservable (T : SignMatrix) (f : Fin 2 → Fin 2 → ℝ) :
    SignMatrix := Matrix.of (fun i j ↦ T i j*f i j)

theorem growingDensity_signWindow_sum_eq_contraction {m n : ℕ}
    (A : Fin m → SignMatrix) (T : SignMatrix) (C : Fin n → SignMatrix)
    (L R : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) :
    (∑ s,growingDensityTransferSignWeight L R (Fin.append A (Fin.cons T C)) s*
      growingDensitySignWindowPair m n f s) =
      (L ᵥ* ((List.ofFn A).prod * growingDensitySignTransferWithObservable T f * (List.ofFn C).prod)) ⬝ᵥ R := by
  rw [growingDensity_signWindow_sum_insertion,← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul]
  simp_rw [dotProduct,Matrix.vecMul_apply_eq_sum]
  simp only [Fintype.sum_prod_type,growingDensityTransferLocalWeight,Fin.sum_univ_two,
    growingDensitySignTransferWithObservable,Matrix.of_apply]
  ring

theorem growingDensity_signWindow_sum_eq_exteriorMessages {l m n r : ℕ}
    (A₀ : Fin l → SignMatrix) (A : Fin m → SignMatrix) (T : SignMatrix)
    (C : Fin n → SignMatrix) (C₀ : Fin r → SignMatrix) (L R : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) :
    let L' := L ᵥ* (List.ofFn A₀).prod
    let R' := (List.ofFn C₀).prod *ᵥ R
    (∑ s,growingDensityTransferSignWeight L R
      (Fin.append (Fin.append A₀ A) (Fin.cons T (Fin.append C C₀))) s *
          growingDensitySignWindowPair (l+m) (n+r) f s) =
      ∑ s,growingDensityTransferSignWeight L' R' (Fin.append A (Fin.cons T C)) s *
        growingDensitySignWindowPair m n f s := by
  intro L' R'
  rw [growingDensity_signWindow_sum_eq_contraction,growingDensity_signWindow_sum_eq_contraction]
  rw [List.ofFn_fin_append,List.ofFn_fin_append,List.prod_append,List.prod_append]
  dsimp only [L',R']
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  simp only [mul_assoc,Matrix.vecMul_vecMul]

theorem growingDensitySignWindowExpectation_eq_exteriorMessages {l m n r : ℕ}
    (A₀ : Fin l → SignMatrix) (A : Fin m → SignMatrix) (T : SignMatrix)
    (C : Fin n → SignMatrix) (C₀ : Fin r → SignMatrix) (L R : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) :
    growingDensitySignWindowExpectation L R
      (Fin.append (Fin.append A₀ A) (Fin.cons T (Fin.append C C₀))) f =
    growingDensitySignWindowExpectation (L ᵥ* (List.ofFn A₀).prod) ((List.ofFn C₀).prod *ᵥ R)
      (Fin.append A (Fin.cons T C)) f := by
  unfold growingDensitySignWindowExpectation
  have h := growingDensity_signWindow_sum_eq_exteriorMessages A₀ A T C C₀ L R (fun _ _ ↦ 1)
  simp only [growingDensitySignWindowPair,mul_one] at h
  rw [growingDensity_signWindow_sum_eq_exteriorMessages A₀ A T C C₀ L R f,h]

private theorem growingDensity_ProdSignMatrix_nonneg (A : List SignMatrix)
    (hA : ∀ T∈A, ∀ i j,0≤T i j) : ∀ i j,0≤A.prod i j := by
  induction A with
  | nil =>
    intro i j
    by_cases h : i=j <;> simp [h]
  | cons T A ih =>
    have hT := hA T (by simp)
    have hB : ∀ i j,0≤A.prod i j := ih fun U hU ↦ hA U (by simp [hU])
    intro i j
    rw [List.prod_cons,Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hT i k) (hB k j)

theorem growingDensity_signWindow_messages_nonneg {l r : ℕ}
    (A₀ : Fin l → SignMatrix) (C₀ : Fin r → SignMatrix) (L R : Fin 2 → ℝ)
    (hL : ∀ i,0≤L i) (hR : ∀ i,0≤R i)
    (hA : ∀ a i j,0≤A₀ a i j) (hC : ∀ a i j,0≤C₀ a i j) :
    (∀ i,0≤(L ᵥ* (List.ofFn A₀).prod) i) ∧ (∀ i,0≤((List.ofFn C₀).prod *ᵥ R) i) := by
  have hAp : ∀ i j,0≤(List.ofFn A₀).prod i j :=
    growingDensity_ProdSignMatrix_nonneg _ fun T hT ↦ by
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hT
      exact hA a
  have hCp : ∀ i j,0≤(List.ofFn C₀).prod i j :=
    growingDensity_ProdSignMatrix_nonneg _ fun T hT ↦ by
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hT
      exact hC a
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [Matrix.vecMul_apply_eq_sum]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hL j) (hAp j i)
  · rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCp i j) (hR j)

end NHBandPoisson
