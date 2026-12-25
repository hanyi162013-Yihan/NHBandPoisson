module

public import NHBandPoisson.RevisedCoreEquations

/-! The Gaussian completion in (6.8). The physical end rows have zero
shift and every interior row has shift −w. The independent Gaussian row
bound works for an arbitrary deterministic diagonal. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem ae_revisedCore_diagonal_det {J : Type*} [Fintype J] [DecidableEq J]
    (hW : 0 < W) (d : Site W n → ℂ) (e : J ↪ Site W n) :
    ∀ᵐ A ∂openMatrixLaw W n,
      ((A + Matrix.diagonal d).submatrix e e).det ≠ 0 := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  let E := OpenDirectedEntry W n
  let S : Matrix (Site W n) (Site W n) (MvPolynomial E ℂ) :=
    symbolicOpenMatrix W n + (Matrix.diagonal d).map MvPolynomial.C
  let p := (S.submatrix e e).det
  have hEval (x : E → ℂ) : MvPolynomial.eval x p =
      ((assembleOpen x + Matrix.diagonal d).submatrix e e).det := by
    rw [show p = (S.submatrix e e).det from rfl,RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    have h := congrArg (fun M : BandMatrix W n ↦ M (e i) (e j)) (symbolicOpenMatrix_map_eval x)
    change MvPolynomial.eval x (symbolicOpenMatrix W n (e i) (e j)) = assembleOpen x (e i) (e j) at h
    change MvPolynomial.eval x (symbolicOpenMatrix W n (e i) (e j) +
      MvPolynomial.C (Matrix.diagonal d (e i) (e j))) =
      assembleOpen x (e i) (e j) + Matrix.diagonal d (e i) (e j)
    rw [map_add,h,MvPolynomial.eval_C]
  have hp : p ≠ 0 := by
    obtain ⟨x,hx⟩ := diagonal_realizable_open (fun i : Site W n ↦ 1-d i)
    have hid : (assembleOpen x + Matrix.diagonal d).submatrix e e = 1 := by
      ext i j
      by_cases h : i=j
      · subst j
        simp [hx]
      · simp [hx,e.injective.eq_iff,h]
    intro h
    have hh := hEval x
    rw [h,map_zero,hid,Matrix.det_one] at hh
    exact zero_ne_one hh
  rw [openMatrixLaw,(measurableEmbedding_assembleOpen W n).ae_map_iff]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) p hp] with x hx
  change MvPolynomial.eval x p ≠ 0 at hx
  rwa [hEval] at hx

def revisedCoreEnd (b : Fin n) : Prop := b.val = 0 ∨ b.val+1 = n

instance (b : Fin n) : Decidable (revisedCoreEnd b) := by
  unfold revisedCoreEnd
  infer_instance

def revisedCoreShift (W n : ℕ) (w : ℂ) (x : Site W n) :=
  if revisedCoreEnd x.1 then 0 else -w

def revisedCoreCompletion (w : ℂ) (X : BandMatrix W n) :=
  X + Matrix.diagonal (revisedCoreShift W n w)

theorem ae_revisedCoreCompletion_det (hW : 0 < W) (w : ℂ) :
    ∀ᵐ X ∂openMatrixLaw W n, (revisedCoreCompletion w X).det ≠ 0 :=
  ae_revisedCore_diagonal_det hW (revisedCoreShift W n w) (Function.Embedding.refl _)

theorem revisedCoreCompletion_end (w : ℂ) (X : BandMatrix W n) (i : Site W n)
    (hi : revisedCoreEnd i.1) (j : Site W n) :
    revisedCoreCompletion w X i j = X i j := by
  simp [revisedCoreCompletion,Matrix.diagonal_apply,revisedCoreShift,hi]

theorem revisedCoreCompletion_interior (w : ℂ) (X : BandMatrix W n) (i : Site W n)
    (hi : ¬ revisedCoreEnd i.1) (j : Site W n) :
    revisedCoreCompletion w X i j = shiftedBandMatrix X w i j := by
  by_cases h : i=j
  · subst j
    simp [revisedCoreCompletion,revisedCoreShift,hi,shiftedBandMatrix,sub_eq_add_neg]
  · simp [revisedCoreCompletion,shiftedBandMatrix,h]

theorem revisedCore_window_normalization (i : Site W n) (b : Fin n) (Q : BandMatrix W n) :
    ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b 0 Q) =
    ENNReal.ofReal (Real.sqrt W)⁻¹ * ENNReal.ofReal
      ((restrictedMass (revisedCoreSites (Function.Embedding.refl _) (b,i.2))
        ((shiftedBandMatrix Q 0)⁻¹.col i)) ^ (1/2 : ℝ)) := by
  rw [← ENNReal.ofReal_mul (by positivity),← Real.sqrt_eq_rpow,
    ← Real.sqrt_sq (revisedCoreNorm_nonneg (Function.Embedding.refl _) i b 0 Q),
    revisedCoreNorm_sq,Real.sqrt_div (restrictedMass_nonneg _ _),div_eq_inv_mul]
  rfl

theorem revisedCore_conditional (hW : 0 < W) (i : Site W n) (b : Fin n)
    (Q : BandMatrix W n) (hQ : (principalMinor Q i).det ≠ 0) :
    let e := Function.Embedding.subtype (fun j : Site W n ↦ OpenAdjacent i.1 j.1)
    (∫⁻ x, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b 0
        (addGaussianRow Q i e x))
      ∂Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent i ↦ entryLaw W)) ≤
      ENNReal.ofReal (3 * Real.sqrt 3) * ∑ a ∈ revisedCoreBlocks b,
        ENNReal.ofReal (probeMassRatio i a (pinnedRowCandidate Q 0 i)) := by
  intro e
  let S := revisedCoreSites (Function.Embedding.refl _) (b,i.2)
  have hm : (principalMinor (shiftedBandMatrix Q 0) i).det ≠ 0 := by
    simpa [shiftedBandMatrix] using hQ
  have hi : i ∈ Set.range e := ⟨⟨i,Or.inl rfl⟩,rfl⟩
  have h := lintegral_conditional_resolventColumn_le Q 0 i e hi hm S
    (by positivity : (0:ℝ≥0) < (6 * (W:ℝ≥0))⁻¹)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp_rw [revisedCore_window_normalization,entryLaw_eq_circularGaussian]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h zero_le).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
      show 0 ≤ probeMassRatio i a (pinnedRowCandidate Q 0 i) from Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (revisedCorePath_pinned hW i b (pinnedRowCandidate Q 0 i)
    (blockMass_pinnedRowCandidate_pos Q 0 i)) (by positivity : 0 ≤ (Real.sqrt W)⁻¹)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hw : 0 < Real.sqrt W := by positivity
  field_simp

end NHBandPoisson
