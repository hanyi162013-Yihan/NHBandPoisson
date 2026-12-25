module

public import PeriodicBands.ComplexRegularizedEntryTaylorRemainder
public import PeriodicBands.ComplexBilinearQuadraticMoments

/-! # The actual entry resolvent trace is real linear, and its second variation is real bilinear -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def complexEntryFirstTaylorLinear (i j : ι) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun v := complexHermitizedEntryTrace i j v R
  map_add' u v := by
    simp [complexHermitizedEntryTrace, add_mul, Complex.add_re, add_div]
    <;> ring
  map_smul' r v := by
    simp [complexHermitizedEntryTrace, Complex.real_smul, Complex.mul_re, Complex.mul_im]
    <;> ring

theorem complex_hermitized_entry_trace_matrix_add (i j : ι) (v : ℂ)
    (R S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    complexHermitizedEntryTrace i j v (R + S) =
      complexHermitizedEntryTrace i j v R + complexHermitizedEntryTrace i j v S := by
  simp [complexHermitizedEntryTrace, mul_add, Complex.add_re, add_div] <;> ring

theorem complex_hermitized_entry_trace_matrix_smul (i j : ι) (v : ℂ) (r : ℝ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    complexHermitizedEntryTrace i j v (r • R) = r * complexHermitizedEntryTrace i j v R := by
  simp [complexHermitizedEntryTrace, Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem complex_entry_hermitian_direction_add (i j : ι) (u v : ℂ) :
    complexEntryHermitianDirection i j (u + v) =
      complexEntryHermitianDirection i j u + complexEntryHermitianDirection i j v := by
  change hermitizationLinear (Matrix.single i j (u + v)) = _
  rw [Matrix.single_add, map_add]
  rfl

theorem complex_entry_hermitian_direction_smul (i j : ι) (r : ℝ) (v : ℂ) :
    complexEntryHermitianDirection i j (r • v) = r • complexEntryHermitianDirection i j v := by
  change hermitizationLinear (Matrix.single i j (r • v)) = _
  rw [← Matrix.smul_single, map_smul]
  rfl

def complexEntrySecondTaylorInner (i j : ι) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (u : ℂ) :
    ℂ →ₗ[ℝ] ℝ where
  toFun v := complexHermitizedEntryTrace i j u (-R * complexEntryHermitianDirection i j v * R)
  map_add' v w := by
    rw [complex_entry_hermitian_direction_add, Matrix.mul_add, Matrix.add_mul,
      complex_hermitized_entry_trace_matrix_add]
  map_smul' r v := by
    rw [complex_entry_hermitian_direction_smul, Matrix.mul_smul, Matrix.smul_mul,
      complex_hermitized_entry_trace_matrix_smul]
    rfl

def complexEntrySecondTaylorBilinear (i j : ι) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ where
  toFun u := complexEntrySecondTaylorInner i j R u
  map_add' u v := by
    ext w
    change complexEntryFirstTaylorLinear i j _ (u + v) =
      complexEntryFirstTaylorLinear i j _ u + complexEntryFirstTaylorLinear i j _ v
    exact (complexEntryFirstTaylorLinear i j _).map_add u v
  map_smul' r u := by
    ext w
    change complexEntryFirstTaylorLinear i j _ (r • u) = r • complexEntryFirstTaylorLinear i j _ u
    exact (complexEntryFirstTaylorLinear i j _).map_smul r u

end PeriodicBands
