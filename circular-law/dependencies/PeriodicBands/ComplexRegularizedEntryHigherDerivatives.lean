module

public import PeriodicBands.ComplexRegularizedEntryTrace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Dimension-sharp second and third single-entry derivatives for C.32

The two-entry trace representation keeps the factor 1/N after each
resolvent differentiation. All bounds are uniform in the original matrix.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def complexEntryHermitianDirection (i j : ι) (v : ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := hermitization (Matrix.single i j v)

def complexEntryResolventLine (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (v : ℂ) (t : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  hermitianResolvent (hermitization A + t • complexEntryHermitianDirection i j v) ((η : ℂ) * Complex.I)

def complexRegularizedEntryLine (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (v : ℂ) (t : ℝ) : ℝ :=
  regularizedLogDet (A + t • Matrix.single i j v) η

def complexRegularizedEntryDerivative1 (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (v : ℂ) (t : ℝ) : ℝ :=
  complexHermitizedEntryTrace i j v (complexEntryResolventLine A η i j v t)

def complexRegularizedEntryDerivative2 (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (v : ℂ) (t : ℝ) : ℝ :=
  let R := complexEntryResolventLine A η i j v t
  complexHermitizedEntryTrace i j v (-R * complexEntryHermitianDirection i j v * R)

def complexRegularizedEntryDerivative3 (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (v : ℂ) (t : ℝ) : ℝ :=
  let R := complexEntryResolventLine A η i j v t
  let E := complexEntryHermitianDirection i j v
  complexHermitizedEntryTrace i j v (R * E * R * E * R + R * E * R * E * R)

theorem complex_entryHermitianDirection_norm_le (i j : ι) (v : ℂ) :
    ‖complexEntryHermitianDirection i j v‖ ≤ 2 * ‖v‖ := by
  exact hermitized_single_norm_le i j v

theorem complex_entryResolventLine_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) (t : ℝ) :
    HasDerivAt (complexEntryResolventLine A η i j v)
      (-complexEntryResolventLine A η i j v t * complexEntryHermitianDirection i j v * complexEntryResolventLine A η i j v t) t := by
  have hξ : (((η : ℂ) * Complex.I).im) ≠ 0 := by simpa using hη.ne'
  change HasDerivAt (fun u => hermitianResolvent (hermitization A + u • complexEntryHermitianDirection i j v) _)
    _ t
  exact hasDerivAt_hermitianResolvent_line (hermitization A) (complexEntryHermitianDirection i j v)
    (hermitization_isHermitian A) (hermitization_isHermitian _) hξ t

open scoped Matrix.Norms.Elementwise in
theorem complex_regularizedEntryLine_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) (t : ℝ) :
    HasDerivAt (complexRegularizedEntryLine A η i j v) (complexRegularizedEntryDerivative1 A η i j v t) t := by
  let E : Matrix ι ι ℂ := Matrix.single i j v
  have hPath : HasDerivAt (fun u : ℝ => A + u • E) E t := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id t).smul_const E).const_add A
  have h := ((contDiff_regularizedLogDet (ι := ι) 1 hη).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hPath
  change HasDerivAt (fun u => regularizedLogDet (A + u • E) η)
    (fderiv ℝ (fun B : Matrix ι ι ℂ => regularizedLogDet B η) (A + t • E) (Matrix.single i j v)) t at h
  rw [regularized_log_det_complex_single_derivative_resolvent (A + t • E) hη i j v] at h
  simpa only [complexRegularizedEntryLine, complexRegularizedEntryDerivative1, complexEntryResolventLine,
    complexEntryHermitianDirection, hermitization_real_line, E] using! h

theorem complex_regularizedEntryDerivative1_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) (t : ℝ) :
    HasDerivAt (complexRegularizedEntryDerivative1 A η i j v) (complexRegularizedEntryDerivative2 A η i j v t) t := by
  change HasDerivAt (fun u => complexHermitizedEntryTrace i j v (complexEntryResolventLine A η i j v u)) _ t
  exact hasDerivAt_complex_hermitized_entry_trace i j v (complex_entryResolventLine_hasDerivAt A hη i j v t)

theorem complex_regularizedEntryDerivative2_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) (t : ℝ) :
    HasDerivAt (complexRegularizedEntryDerivative2 A η i j v) (complexRegularizedEntryDerivative3 A η i j v t) t := by
  have hξ : (((η : ℂ) * Complex.I).im) ≠ 0 := by simpa using hη.ne'
  have h := hasDerivAt_hermitianResolvent_mixed_line (hermitization A) (complexEntryHermitianDirection i j v)
    (complexEntryHermitianDirection i j v) (hermitization_isHermitian A) (hermitization_isHermitian _) hξ t
  change HasDerivAt (fun u => complexHermitizedEntryTrace i j v
    (-complexEntryResolventLine A η i j v u * complexEntryHermitianDirection i j v * complexEntryResolventLine A η i j v u)) _ t
  exact hasDerivAt_complex_hermitized_entry_trace i j v h

theorem complex_regularizedEntryLine_iteratedDeriv_two (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) :
    iteratedDeriv 2 (complexRegularizedEntryLine A η i j v) = complexRegularizedEntryDerivative2 A η i j v := by
  have h1 : deriv (complexRegularizedEntryLine A η i j v) = complexRegularizedEntryDerivative1 A η i j v :=
    funext (fun t => (complex_regularizedEntryLine_hasDerivAt A hη i j v t).deriv)
  have h2 : deriv (complexRegularizedEntryDerivative1 A η i j v) = complexRegularizedEntryDerivative2 A η i j v :=
    funext (fun t => (complex_regularizedEntryDerivative1_hasDerivAt A hη i j v t).deriv)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h1, h2]

theorem complex_regularizedEntryLine_iteratedDeriv_three (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) :
    iteratedDeriv 3 (complexRegularizedEntryLine A η i j v) = complexRegularizedEntryDerivative3 A η i j v := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, complex_regularizedEntryLine_iteratedDeriv_two A hη]
  exact funext (fun t => (complex_regularizedEntryDerivative2_hasDerivAt A hη i j v t).deriv)


theorem complex_regularizedEntryDerivative2_norm_bound (A : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) (t : ℝ) :
    ‖complexRegularizedEntryDerivative2 A η i j v t‖ ≤
      2 * ‖v‖ ^ 2 / (Fintype.card ι * η ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hξ : 0 < (((η : ℂ) * Complex.I).im) := by simpa using hη
  have hHerm := hermitian_real_line (hermitization A) (complexEntryHermitianDirection i j v)
    (hermitization_isHermitian A) (hermitization_isHermitian _) t
  have hDiff := hermitianResolventDifferential_norm_bound
    (hermitization A + t • complexEntryHermitianDirection i j v)
    (complexEntryHermitianDirection i j v) hHerm hξ
  rw [hermitianResolventDifferential_apply] at hDiff
  simp only [Complex.mul_I_im, Complex.ofReal_re] at hDiff
  calc
    _ ≤ ‖v‖ * ‖-complexEntryResolventLine A η i j v t * complexEntryHermitianDirection i j v *
        complexEntryResolventLine A η i j v t‖ / Fintype.card ι :=
      complex_hermitized_entry_trace_norm_bound i j v _
    _ ≤ (‖v‖ * (‖complexEntryHermitianDirection i j v‖ / η ^ 2)) / Fintype.card ι :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDiff (norm_nonneg v)) hn.le
    _ ≤ (‖v‖ * (2 * ‖v‖ / η ^ 2)) / Fintype.card ι :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (complex_entryHermitianDirection_norm_le i j v) (sq_nonneg η))
        (norm_nonneg v)) hn.le
    _ = _ := by ring

theorem complex_regularizedEntryDerivative3_norm_bound (A : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) (t : ℝ) :
    ‖complexRegularizedEntryDerivative3 A η i j v t‖ ≤
      8 * ‖v‖ ^ 3 / (Fintype.card ι * η ^ 3) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hξ : 0 < (((η : ℂ) * Complex.I).im) := by simpa using hη
  have hHerm := hermitian_real_line (hermitization A) (complexEntryHermitianDirection i j v)
    (hermitization_isHermitian A) (hermitization_isHermitian _) t
  have hMixed := hermitianResolvent_mixed_norm_bound
    (hermitization A + t • complexEntryHermitianDirection i j v)
    (complexEntryHermitianDirection i j v) (complexEntryHermitianDirection i j v) hHerm hξ
  dsimp only at hMixed
  simp only [Complex.mul_I_im, Complex.ofReal_re] at hMixed
  have hSq := pow_le_pow_left₀ (norm_nonneg _) (complex_entryHermitianDirection_norm_le i j v) 2
  calc
    _ ≤ ‖v‖ * ‖complexEntryResolventLine A η i j v t * complexEntryHermitianDirection i j v *
        complexEntryResolventLine A η i j v t * complexEntryHermitianDirection i j v *
        complexEntryResolventLine A η i j v t +
      complexEntryResolventLine A η i j v t * complexEntryHermitianDirection i j v *
        complexEntryResolventLine A η i j v t * complexEntryHermitianDirection i j v *
        complexEntryResolventLine A η i j v t‖ / Fintype.card ι :=
      complex_hermitized_entry_trace_norm_bound i j v _
    _ ≤ (‖v‖ * (2 * ‖complexEntryHermitianDirection i j v‖ *
        ‖complexEntryHermitianDirection i j v‖ / η ^ 3)) / Fintype.card ι :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMixed (norm_nonneg v)) hn.le
    _ ≤ (‖v‖ * (8 * ‖v‖ ^ 2 / η ^ 3)) / Fintype.card ι := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
      apply div_le_div_of_nonneg_right _ (pow_nonneg hη.le 3)
      nlinarith
    _ = _ := by ring

end PeriodicBands
