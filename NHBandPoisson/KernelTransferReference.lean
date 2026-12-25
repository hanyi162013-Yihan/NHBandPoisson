module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-! The flat transfer matrix and its commutator in Appendix D. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

/-- The reference transfer matrix, in sign order plus then minus. -/
noncomputable def kernelReferenceTransfer (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := (1 - q) / 3
  let t := q / (1 - q)
  !![b * ((2+t)/3), b; b * ((1+2*t)/3), b * ((2+t)/3)]

/-- The derivative in the constant direction at the reference row. -/
noncomputable def kernelReferenceDerivative (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := (1 - q) / 3
  let t := q / (1 - q)
  !![b*(t/2), 0; 0, -b*(t/2)]

/-- The upper off-diagonal matrix generating the reference derivative. -/
noncomputable def kernelReferenceGenerator (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let t := q / (1 - q)
  !![0, t / (2 * ((1+2*t)/3)); 0, 0]

theorem kernelReferenceTransfer_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (i j : Fin 2) :
    0 < kernelReferenceTransfer q i j := by
  have hb : 0 < (1-q)/3 := by linarith
  have ht : 0 ≤ q/(1-q) := div_nonneg hq₀ (by linarith)
  fin_cases i <;> fin_cases j
  · exact mul_pos hb (by positivity : 0 < (2+q/(1-q))/3)
  · exact hb
  · exact mul_pos hb (by positivity : 0 < (1+2*(q/(1-q)))/3)
  · exact mul_pos hb (by positivity : 0 < (2+q/(1-q))/3)

/-- The first-order variation at the flat row is a matrix commutator. -/
theorem kernelReferenceDerivative_eq_commutator {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    kernelReferenceDerivative q =
      kernelReferenceGenerator q * kernelReferenceTransfer q -
        kernelReferenceTransfer q * kernelReferenceGenerator q := by
  let b := (1 - q) / 3
  let t := q / (1 - q)
  have ht : 0 ≤ t := div_nonneg hq₀ (by linarith)
  have hc : 2 * ((1+2*t)/3) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernelReferenceDerivative, kernelReferenceTransfer, kernelReferenceGenerator,
      ← show t = q/(1-q) from rfl,
      ← show b = (1-q)/3 from rfl] <;> field_simp [hc]; ring

end NHBandPoisson
