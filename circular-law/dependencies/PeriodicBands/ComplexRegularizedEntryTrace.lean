module

public import PeriodicBands.RegularizedEntryResolventTrace

/-! # Complex single-entry directions retain the dimension-sharp two-entry resolvent trace -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def complexHermitizedEntryTrace (i j : ι) (v : ℂ) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : ℝ :=
  (v * R (Sum.inr j) (Sum.inl i) + conj v * R (Sum.inl i) (Sum.inr j)).re / (2 * Fintype.card ι)

theorem complex_hermitized_entry_trace_norm_bound (i j : ι) (v : ℂ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    ‖complexHermitizedEntryTrace i j v R‖ ≤ ‖v‖ * ‖R‖ / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold complexHermitizedEntryTrace
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (Fintype.card ι : ℝ))]
  calc
    _ ≤ ‖v * R (Sum.inr j) (Sum.inl i) + conj v * R (Sum.inl i) (Sum.inr j)‖ /
        (2 * Fintype.card ι) := div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
    _ ≤ (‖v * R (Sum.inr j) (Sum.inl i)‖ + ‖conj v * R (Sum.inl i) (Sum.inr j)‖) /
        (2 * Fintype.card ι) := div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ ≤ (‖v‖ * ‖R‖ + ‖v‖ * ‖R‖) / (2 * Fintype.card ι) := by
      simp only [norm_mul, Complex.norm_conj]
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (matrix_entry_norm_le_operator R _ _) (norm_nonneg v))
        (mul_le_mul_of_nonneg_left (matrix_entry_norm_le_operator R _ _) (norm_nonneg v))) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_complex_hermitized_entry_trace (i j : ι) (v : ℂ)
    {R : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {R' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {t : ℝ}
    (hR : HasDerivAt R R' t) :
    HasDerivAt (fun u => complexHermitizedEntryTrace i j v (R u))
      (complexHermitizedEntryTrace i j v R') t := by
  have h1 := ((matrixEntryCLM (Sum.inr j) (Sum.inl i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hR
  have h2 := ((matrixEntryCLM (Sum.inl i) (Sum.inr j)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hR
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((h1.const_mul v).add (h2.const_mul (conj v)))).div_const (2 * Fintype.card ι : ℝ)
  simpa only [complexHermitizedEntryTrace, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    matrixEntryCLM_apply, Complex.reCLM_apply, Pi.add_apply] using! h

theorem regularized_log_det_complex_single_derivative_resolvent
    (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) :
    fderiv ℝ (fun B : Matrix ι ι ℂ => regularizedLogDet B η) A (Matrix.single i j v) =
      complexHermitizedEntryTrace i j v (hermitianResolvent (hermitization A) ((η : ℂ) * Complex.I)) := by
  rw [fderiv_regularizedLogDet_trace_form A _ hη, Matrix.trace_mul_single]
  simp only [op_smul_eq_smul, smul_eq_mul]
  unfold complexHermitizedEntryTrace
  rw [hermitization_resolvent_blocks A hη]
  simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂]
  let B := (regularizedGram A η)⁻¹
  have hB : B.IsHermitian := (regularizedGram_isHermitian A η).inv
  have hAdj : (B * Aᴴ)ᴴ = A * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.eq]
  have hEntry : (A * B) i j = conj ((B * Aᴴ) j i) := by
    simpa only [Matrix.conjTranspose_apply, Complex.star_def] using
      (congrArg (fun M : Matrix ι ι ℂ => M i j) hAdj).symm
  change (v * (B * Aᴴ) j i).re / Fintype.card ι =
    (v * (B * Aᴴ) j i + conj v * (A * B) i j).re / (2 * Fintype.card ι)
  rw [hEntry]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end PeriodicBands
