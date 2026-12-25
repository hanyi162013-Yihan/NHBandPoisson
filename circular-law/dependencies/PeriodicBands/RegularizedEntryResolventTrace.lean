module

public import PeriodicBands.RegularizedEntryGradient
public import EllipticLaw.Appendix.SparseHermitianBlocks
public import EllipticLaw.Appendix.HermitianResolventDirections

/-! # A single real entry derivative is a two-entry Hermitized resolvent trace

Only two resolvent entries occur, preserving the 1/N normalization when this
formula is differentiated again. The identity holds at every matrix.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def hermitizedEntryTrace (i j : ι) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : ℝ :=
  (R (Sum.inr j) (Sum.inl i) + R (Sum.inl i) (Sum.inr j)).re / (2 * Fintype.card ι)

theorem hermitizedEntryTrace_norm_bound (i j : ι) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    ‖hermitizedEntryTrace i j R‖ ≤ ‖R‖ / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold hermitizedEntryTrace
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (Fintype.card ι : ℝ))]
  calc
    _ ≤ (‖R (Sum.inr j) (Sum.inl i) + R (Sum.inl i) (Sum.inr j)‖) / (2 * Fintype.card ι) :=
      div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
    _ ≤ (‖R (Sum.inr j) (Sum.inl i)‖ + ‖R (Sum.inl i) (Sum.inr j)‖) / (2 * Fintype.card ι) :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ ≤ (‖R‖ + ‖R‖) / (2 * Fintype.card ι) :=
      div_le_div_of_nonneg_right (add_le_add (matrix_entry_norm_le_operator R _ _) (matrix_entry_norm_le_operator R _ _)) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_hermitizedEntryTrace (i j : ι)
    {R : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {R' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {t : ℝ}
    (hR : HasDerivAt R R' t) :
    HasDerivAt (fun u => hermitizedEntryTrace i j (R u)) (hermitizedEntryTrace i j R') t := by
  have h1 := ((matrixEntryCLM (Sum.inr j) (Sum.inl i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hR
  have h2 := ((matrixEntryCLM (Sum.inl i) (Sum.inr j)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hR
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1.add h2)).div_const (2 * Fintype.card ι : ℝ)
  simpa only [hermitizedEntryTrace, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    matrixEntryCLM_apply, Complex.reCLM_apply, Pi.add_apply] using! h

theorem regularizedLogDet_single_derivative_resolvent (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) :
    fderiv ℝ (fun B : Matrix ι ι ℂ => regularizedLogDet B η) A (Matrix.single i j 1) =
      hermitizedEntryTrace i j (hermitianResolvent (hermitization A) ((η : ℂ) * Complex.I)) := by
  rw [fderiv_regularizedLogDet_trace_form A _ hη, Matrix.trace_mul_single]
  simp only [MulOpposite.op_one, one_smul]
  unfold hermitizedEntryTrace
  rw [hermitization_resolvent_blocks A hη]
  simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂]
  let B := (regularizedGram A η)⁻¹
  have hB : B.IsHermitian := (regularizedGram_isHermitian A η).inv
  have hAdj : (B * Aᴴ)ᴴ = A * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.eq]
  have hEntry : (A * B) i j = conj ((B * Aᴴ) j i) := by
    simpa only [Matrix.conjTranspose_apply, Complex.star_def] using (congrArg (fun M : Matrix ι ι ℂ => M i j) hAdj).symm
  change ((B * Aᴴ) j i).re / Fintype.card ι = ((B * Aᴴ) j i + (A * B) i j).re / (2 * Fintype.card ι)
  rw [hEntry]
  simp only [Complex.add_re, Complex.conj_re]
  ring

theorem hermitization_real_line (A E : Matrix ι ι ℂ) (t : ℝ) :
    hermitization (A + t • E) = hermitization A + t • hermitization E := by
  change hermitizationLinear (A + t • E) = hermitizationLinear A + t • hermitizationLinear E
  rw [map_add, map_smul]

end PeriodicBands
