module

public import NHBandPoisson.HermitianConeMeasure
public import NHBandPoisson.ComplexUnitaryHaar

/-! A complex exponential path through a positive matrix, unitary on the imaginary axis. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

def ginibreHaarSpectralPath (V : U) (h : Fin k → ℝ) (s : ℂ) : M :=
  Unitary.conjStarAlgAut ℂ _ V (Matrix.diagonal (fun i ↦ Complex.exp (s*(h i:ℂ))))

theorem ginibreHaarSpectralPath_eq_mul (V : U) (h : Fin k → ℝ) (s : ℂ) :
    ginibreHaarSpectralPath V h s =
      V.val * Matrix.diagonal (fun i ↦ Complex.exp (s*(h i:ℂ))) * V.valᴴ :=
  Unitary.conjStarAlgAut_apply V _

theorem ginibreHaarSpectralPath_zero (V : U) (h : Fin k → ℝ) :
    ginibreHaarSpectralPath V h 0 = 1 := by
  simp [ginibreHaarSpectralPath,Matrix.diagonal_one]

theorem ginibreHaarSpectralPath_mul_neg (V : U) (h : Fin k → ℝ) (s : ℂ) :
    ginibreHaarSpectralPath V h s * ginibreHaarSpectralPath V h (-s) = 1 := by
  unfold ginibreHaarSpectralPath
  rw [← map_mul,← map_one (Unitary.conjStarAlgAut ℂ _ V), Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  rw [← Complex.exp_add]
  have : s*(h i:ℂ) + (-s)*(h i:ℂ) = 0 := by ring
  rw [this,Complex.exp_zero]

theorem ginibreHaarSpectralPath_conjTranspose_imaginary (V : U) (h : Fin k → ℝ) (t : ℝ) :
    (ginibreHaarSpectralPath V h ((t:ℂ)*Complex.I))ᴴ =
      ginibreHaarSpectralPath V h (-((t:ℂ)*Complex.I)) := by
  simp only [ginibreHaarSpectralPath_eq_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hD : (Matrix.diagonal (fun i : Fin k ↦ Complex.exp (((t:ℂ)*Complex.I)*(h i:ℂ))))ᴴ =
    Matrix.diagonal (fun i : Fin k ↦ Complex.exp ((-((t:ℂ)*Complex.I))*(h i:ℂ))) := by
    ext i j
    by_cases hEq : i=j
    · subst j
      simp only [Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,Complex.star_def,
        ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
    · simp [Matrix.conjTranspose_apply,hEq,Ne.symm hEq]
  rw [hD,Matrix.mul_assoc]

def ginibreHaarSpectralPath_unitary (V : U) (h : Fin k → ℝ) (t : ℝ) : U :=
  ⟨ginibreHaarSpectralPath V h ((t:ℂ)*Complex.I),
    Matrix.mem_unitaryGroup_iff.mpr (by
      change ginibreHaarSpectralPath V h ((t:ℂ)*Complex.I) *
        (ginibreHaarSpectralPath V h ((t:ℂ)*Complex.I))ᴴ = 1
      rw [ginibreHaarSpectralPath_conjTranspose_imaginary,ginibreHaarSpectralPath_mul_neg])⟩

theorem exists_ginibreHaarSpectralPath_one (B : M) (hB : B.PosDef) :
    ∃ V : U, ∃ h : Fin k → ℝ, ginibreHaarSpectralPath V h 1 = B := by
  let V := hB.isHermitian.eigenvectorUnitary
  let h (i : Fin k) := Real.log (hB.isHermitian.eigenvalues i)
  refine ⟨V,h,?_⟩
  unfold ginibreHaarSpectralPath
  have he (i : Fin k) : Complex.exp (1*(h i:ℂ)) = (hB.isHermitian.eigenvalues i:ℂ) := by
    rw [one_mul,← Complex.ofReal_exp,Real.exp_log (hB.eigenvalues_pos i)]
  simp_rw [he]
  exact hB.isHermitian.spectral_theorem.symm

end NHBandPoisson
