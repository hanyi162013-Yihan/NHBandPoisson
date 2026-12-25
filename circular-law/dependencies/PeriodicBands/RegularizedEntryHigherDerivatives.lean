module

public import PeriodicBands.RegularizedEntryResolventTrace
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

def entryHermitianDirection (i j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := hermitization (Matrix.single i j 1)

def entryResolventLine (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (t : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  hermitianResolvent (hermitization A + t • entryHermitianDirection i j) ((η : ℂ) * Complex.I)

def regularizedEntryLine (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (t : ℝ) : ℝ :=
  regularizedLogDet (A + t • Matrix.single i j 1) η

def regularizedEntryDerivative1 (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (t : ℝ) : ℝ :=
  hermitizedEntryTrace i j (entryResolventLine A η i j t)

def regularizedEntryDerivative2 (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (t : ℝ) : ℝ :=
  let R := entryResolventLine A η i j t
  hermitizedEntryTrace i j (-R * entryHermitianDirection i j * R)

def regularizedEntryDerivative3 (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (t : ℝ) : ℝ :=
  let R := entryResolventLine A η i j t
  let E := entryHermitianDirection i j
  hermitizedEntryTrace i j (R * E * R * E * R + R * E * R * E * R)

theorem entryHermitianDirection_norm_le (i j : ι) : ‖entryHermitianDirection i j‖ ≤ 2 := by
  simpa only [entryHermitianDirection, norm_one, mul_one] using hermitized_single_norm_le i j 1

theorem entryResolventLine_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (t : ℝ) :
    HasDerivAt (entryResolventLine A η i j)
      (-entryResolventLine A η i j t * entryHermitianDirection i j * entryResolventLine A η i j t) t := by
  have hξ : (((η : ℂ) * Complex.I).im) ≠ 0 := by simpa using hη.ne'
  change HasDerivAt (fun u => hermitianResolvent (hermitization A + u • entryHermitianDirection i j) _)
    _ t
  exact hasDerivAt_hermitianResolvent_line (hermitization A) (entryHermitianDirection i j)
    (hermitization_isHermitian A) (hermitization_isHermitian _) hξ t

open scoped Matrix.Norms.Elementwise in
theorem regularizedEntryLine_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (t : ℝ) :
    HasDerivAt (regularizedEntryLine A η i j) (regularizedEntryDerivative1 A η i j t) t := by
  let E : Matrix ι ι ℂ := Matrix.single i j 1
  have hPath : HasDerivAt (fun u : ℝ => A + u • E) E t := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id t).smul_const E).const_add A
  have h := ((contDiff_regularizedLogDet (ι := ι) 1 hη).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hPath
  change HasDerivAt (fun u => regularizedLogDet (A + u • E) η)
    (fderiv ℝ (fun B : Matrix ι ι ℂ => regularizedLogDet B η) (A + t • E) (Matrix.single i j 1)) t at h
  rw [regularizedLogDet_single_derivative_resolvent (A + t • E) hη i j] at h
  simpa only [regularizedEntryLine, regularizedEntryDerivative1, entryResolventLine,
    entryHermitianDirection, hermitization_real_line, E] using! h

theorem regularizedEntryDerivative1_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (t : ℝ) :
    HasDerivAt (regularizedEntryDerivative1 A η i j) (regularizedEntryDerivative2 A η i j t) t := by
  change HasDerivAt (fun u => hermitizedEntryTrace i j (entryResolventLine A η i j u)) _ t
  exact hasDerivAt_hermitizedEntryTrace i j (entryResolventLine_hasDerivAt A hη i j t)

theorem regularizedEntryDerivative2_hasDerivAt (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (t : ℝ) :
    HasDerivAt (regularizedEntryDerivative2 A η i j) (regularizedEntryDerivative3 A η i j t) t := by
  have hξ : (((η : ℂ) * Complex.I).im) ≠ 0 := by simpa using hη.ne'
  have h := hasDerivAt_hermitianResolvent_mixed_line (hermitization A) (entryHermitianDirection i j)
    (entryHermitianDirection i j) (hermitization_isHermitian A) (hermitization_isHermitian _) hξ t
  change HasDerivAt (fun u => hermitizedEntryTrace i j
    (-entryResolventLine A η i j u * entryHermitianDirection i j * entryResolventLine A η i j u)) _ t
  exact hasDerivAt_hermitizedEntryTrace i j h

theorem regularizedEntryLine_iteratedDeriv_two (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) :
    iteratedDeriv 2 (regularizedEntryLine A η i j) = regularizedEntryDerivative2 A η i j := by
  have h1 : deriv (regularizedEntryLine A η i j) = regularizedEntryDerivative1 A η i j :=
    funext (fun t => (regularizedEntryLine_hasDerivAt A hη i j t).deriv)
  have h2 : deriv (regularizedEntryDerivative1 A η i j) = regularizedEntryDerivative2 A η i j :=
    funext (fun t => (regularizedEntryDerivative1_hasDerivAt A hη i j t).deriv)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h1, h2]

theorem regularizedEntryLine_iteratedDeriv_three (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) :
    iteratedDeriv 3 (regularizedEntryLine A η i j) = regularizedEntryDerivative3 A η i j := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, regularizedEntryLine_iteratedDeriv_two A hη]
  exact funext (fun t => (regularizedEntryDerivative2_hasDerivAt A hη i j t).deriv)

theorem regularizedEntryDerivative2_norm_bound (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (t : ℝ) :
    ‖regularizedEntryDerivative2 A η i j t‖ ≤ 2 / (Fintype.card ι * η ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hξ : 0 < (((η : ℂ) * Complex.I).im) := by simpa using hη
  have hHerm := hermitian_real_line (hermitization A) (entryHermitianDirection i j)
    (hermitization_isHermitian A) (hermitization_isHermitian _) t
  have hDiff := hermitianResolventDifferential_norm_bound
    (hermitization A + t • entryHermitianDirection i j) (entryHermitianDirection i j) hHerm hξ
  rw [hermitianResolventDifferential_apply] at hDiff
  simp only [Complex.mul_I_im, Complex.ofReal_re] at hDiff
  calc
    _ ≤ ‖-entryResolventLine A η i j t * entryHermitianDirection i j * entryResolventLine A η i j t‖ / Fintype.card ι :=
      hermitizedEntryTrace_norm_bound i j _
    _ ≤ (‖entryHermitianDirection i j‖ / η ^ 2) / Fintype.card ι :=
      div_le_div_of_nonneg_right hDiff hn.le
    _ ≤ (2 / η ^ 2) / Fintype.card ι :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (entryHermitianDirection_norm_le i j) (sq_nonneg η)) hn.le
    _ = _ := by ring

theorem regularizedEntryDerivative3_norm_bound (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (t : ℝ) :
    ‖regularizedEntryDerivative3 A η i j t‖ ≤ 8 / (Fintype.card ι * η ^ 3) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hξ : 0 < (((η : ℂ) * Complex.I).im) := by simpa using hη
  have hHerm := hermitian_real_line (hermitization A) (entryHermitianDirection i j)
    (hermitization_isHermitian A) (hermitization_isHermitian _) t
  have hMixed := hermitianResolvent_mixed_norm_bound
    (hermitization A + t • entryHermitianDirection i j) (entryHermitianDirection i j) (entryHermitianDirection i j) hHerm hξ
  dsimp only at hMixed
  simp only [Complex.mul_I_im, Complex.ofReal_re] at hMixed
  have hSq := pow_le_pow_left₀ (norm_nonneg _) (entryHermitianDirection_norm_le i j) 2
  calc
    _ ≤ ‖entryResolventLine A η i j t * entryHermitianDirection i j * entryResolventLine A η i j t * entryHermitianDirection i j * entryResolventLine A η i j t +
        entryResolventLine A η i j t * entryHermitianDirection i j * entryResolventLine A η i j t * entryHermitianDirection i j * entryResolventLine A η i j t‖ / Fintype.card ι :=
      hermitizedEntryTrace_norm_bound i j _
    _ ≤ (2 * ‖entryHermitianDirection i j‖ * ‖entryHermitianDirection i j‖ / η ^ 3) / Fintype.card ι :=
      div_le_div_of_nonneg_right hMixed hn.le
    _ ≤ (8 / η ^ 3) / Fintype.card ι := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply div_le_div_of_nonneg_right _ (pow_nonneg hη.le 3)
      nlinarith
    _ = _ := by ring

end PeriodicBands
