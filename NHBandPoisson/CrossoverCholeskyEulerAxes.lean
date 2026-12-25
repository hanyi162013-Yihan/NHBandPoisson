module

public import NHBandPoisson.GinibreFrameTriangularChart
public import NHBandPoisson.GinibreFrameTangentGaussian
public import Mathlib.Data.Matrix.Basis

/-! On a single orthonormal coordinate axis the Cholesky increment
is exactly a one-parameter diagonal or shear flow. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverCholeskyGaussianIncrement {k : ℕ} (x : K[k]→ℝ) : M[k] :=
  ginibreFrameTriangular (ginibreHermitianTangentOfComponents x)

theorem crossoverCholeskyGaussianIncrement_diagonal_axis {k : ℕ} (i : Fin k) (t : ℝ) :
    crossoverCholeskyGaussianIncrement (Pi.single (Sum.inl i : K[k]) t)=
      Matrix.diagonal (fun j ↦ (Real.exp ((Pi.single i t : Fin k→ℝ) j/2):ℂ)) := by
  let x := ginibreHermitianTangentOfComponents (Pi.single (Sum.inl i : K[k]) t)
  have h : ginibreFrameShear x=0 := by
    ext a b
    by_cases hab : b < a <;> simp [x,ginibreFrameShear,ginibreHermitianTangentOfComponents,Pi.single_apply,hab] <;> rfl
  have hInv : (1:M[k])⁻¹=1 := Matrix.inv_eq_right_inv (by simp)
  change ginibreFrameTriangular x=_
  rw [ginibreFrameTriangular,h,sub_zero,hInv,Matrix.one_mul]
  congr 1
  funext j
  simp [ginibreFrameDiagonal,x,ginibreHermitianTangentOfComponents,Pi.single_apply]

private theorem crossoverFlagLowerEntry_eq_iff {k : ℕ} (p q : FlagLowerEntry k) :
    p=q ↔ p.1=q.1 ∧ (p.2:Fin k)=q.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases p with ⟨i,⟨j,h⟩⟩
    rcases q with ⟨a,⟨b,h'⟩⟩
    intro H
    change i=a ∧ j=b at H
    obtain ⟨rfl,rfl⟩ := H
    rfl

def crossoverCholeskyShearAxisLabel {k : ℕ} (p : FlagLowerEntry k) (d : Fin 2) : K[k] :=
  Sum.inr (if d=0 then Sum.inl p else Sum.inr p)

def crossoverCholeskyShearAxisEntry (d : Fin 2) (t : ℝ) : ℂ :=
  if d=0 then (t/Real.sqrt 2:ℝ) else -Complex.I*(t/Real.sqrt 2:ℝ)

theorem crossoverCholeskyGaussianIncrement_shear_axis {k : ℕ}
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) :
    crossoverCholeskyGaussianIncrement (Pi.single (crossoverCholeskyShearAxisLabel p d) t)=
      1+Matrix.single p.2.val p.1 (crossoverCholeskyShearAxisEntry d t) := by
  let x := ginibreHermitianTangentOfComponents (Pi.single (crossoverCholeskyShearAxisLabel p d) t)
  let S : M[k] := Matrix.single p.2.val p.1 (crossoverCholeskyShearAxisEntry d t)
  have hD : ginibreFrameDiagonal x=1 := by
    unfold ginibreFrameDiagonal
    rw [← Matrix.diagonal_one]
    congr 1
    funext j
    fin_cases d <;> simp [x,crossoverCholeskyShearAxisLabel,ginibreHermitianTangentOfComponents,Pi.single_apply]
  have hS : ginibreFrameShear x=S := by
    ext i j
    by_cases hij : j < i
    · have hEq : (⟨j,i,hij⟩ : FlagLowerEntry k)=p ↔ j=p.1 ∧ i=p.2 :=
        crossoverFlagLowerEntry_eq_iff _ _
      by_cases h : (⟨j,i,hij⟩ : FlagLowerEntry k)=p
      · rcases hEq.mp h with ⟨rfl,rfl⟩
        fin_cases d <;>
          simp [x,S,crossoverCholeskyShearAxisLabel,crossoverCholeskyShearAxisEntry,ginibreFrameShear,
            ginibreHermitianTangentOfComponents,hij,Pi.single_apply] <;>
          apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
      · have hS₀ : S i j=0 := Matrix.single_apply_of_ne _ _ _ _ _
          (fun he ↦ h (hEq.mpr ⟨he.2.symm,he.1.symm⟩))
        fin_cases d <;> simp [x,crossoverCholeskyShearAxisLabel,ginibreFrameShear,
          ginibreHermitianTangentOfComponents,hij,h,Pi.single_apply,hS₀] <;> rfl
    · have hS₀ : S i j=0 := Matrix.single_apply_of_ne _ _ _ _ _ (by
        rintro ⟨rfl,rfl⟩
        exact hij p.2.property)
      simp [ginibreFrameShear,hij,hS₀]
  have hSq : S*S=0 :=
    Matrix.single_mul_single_of_ne (crossoverCholeskyShearAxisEntry d t) p.2.val p.1 p.2.val p.2.property.ne _
  change ginibreFrameTriangular x=1+S
  rw [ginibreFrameTriangular,hS,hD,Matrix.mul_one]
  apply Matrix.inv_eq_right_inv
  rw [sub_mul,mul_add,mul_add,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,hSq,add_zero,add_sub_cancel_right]

end NHBandPoisson
