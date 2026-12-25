module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! By expanding the two determinants, integration of the intermediate
variables gives the determinant of the integrated one-variable kernel. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
local notation "P" => Equiv.Perm (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private def ginibreDetSign (σ : P) : ℂ := (↑(Equiv.Perm.sign σ : ℤˣ) : ℤ)

private theorem ginibreDetSign_mul_self (σ : P) : ginibreDetSign σ*ginibreDetSign σ=1 := by
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [ginibreDetSign,h]

theorem integral_ginibreAlternatingKernel_comp (ν : Measure Ω) [SigmaFinite ν]
    (f g : Fin k → Ω → ℂ) (hfg : ∀ i j, Integrable (fun y ↦ f i y*g j y) ν) :
    (∫ y : Fin k → Ω, (Matrix.of fun i j ↦ f j (y i)).det*
      (Matrix.of fun i j ↦ g j (y i)).det ∂(Measure.pi fun _ : Fin k ↦ ν)) =
        (k.factorial:ℂ)*(Matrix.of fun i j ↦ ∫ y, f i y*g j y ∂ν).det := by
  classical
  let A : M := Matrix.of fun i j ↦ ∫ y, f i y*g j y ∂ν
  let ω : Measure (Fin k → Ω) := Measure.pi fun _ : Fin k ↦ ν
  let F (σ ρ : P) (y : Fin k → Ω) : ℂ :=
    (ginibreDetSign σ*ginibreDetSign ρ)*∏ i, f (σ i) (y i)*g (ρ i) (y i)
  have hF (σ ρ : P) : Integrable (F σ ρ) ω :=
    (Integrable.fin_nat_prod (f := fun i y ↦ f (σ i) y*g (ρ i) y)
      (μ := fun _ : Fin k ↦ ν) fun i ↦ hfg (σ i) (ρ i)).const_mul _
  have hDet (y : Fin k → Ω) :
      (Matrix.of fun i j ↦ f j (y i)).det*(Matrix.of fun i j ↦ g j (y i)).det =
        ∑ σ, ∑ ρ, F σ ρ y := by
    rw [← Matrix.det_transpose (Matrix.of fun i j ↦ f j (y i)),
      ← Matrix.det_transpose (Matrix.of fun i j ↦ g j (y i))]
    simp only [Matrix.det_apply',Matrix.transpose_apply,Matrix.of_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,F,Finset.prod_mul_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro ρ _
    unfold ginibreDetSign
    ac_rfl
  have hInt (σ ρ : P) :
      (∫ y : Fin k → Ω, F σ ρ y ∂ω) = (ginibreDetSign σ*ginibreDetSign ρ)*∏ i, A (σ i) (ρ i) := by
    unfold F ω
    rw [integral_const_mul,integral_fin_nat_prod_eq_prod
      (μ := fun _ : Fin k ↦ ν) (fun i y ↦ f (σ i) y*g (ρ i) y)]
    rfl
  have hInner (σ : P) : (∑ ρ : P, ginibreDetSign ρ*∏ i, A (σ i) (ρ i)) =
      ginibreDetSign σ*A.det := by
    let B := (A.submatrix σ id)ᵀ
    have hB : (∑ ρ : P, ginibreDetSign ρ*∏ i, A (σ i) (ρ i))=B.det := by
      rw [Matrix.det_apply']
      rfl
    rw [hB]
    unfold B ginibreDetSign
    rw [Matrix.det_transpose,Matrix.det_permute]
  simp_rw [hDet]
  change (∫ y, ∑ σ, ∑ ρ, F σ ρ y ∂ω) = (k.factorial:ℂ)*A.det
  rw [integral_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun ρ _ ↦ hF σ ρ))]
  simp_rw [integral_finsetSum _ (fun _ _ ↦ hF _ _),hInt,mul_assoc,← Finset.mul_sum,hInner,
    ← mul_assoc,ginibreDetSign_mul_self,one_mul]
  simp [Finset.sum_const,Fintype.card_perm,nsmul_eq_mul]

end NHBandPoisson
