module

public import PeriodicBands.BoundedOriginalResolventIntegration

/-! # The actual scalar resolvent expansion and its two covariance terms -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entryHermitianDirection_expansion (i j : ι) :
    entryHermitianDirection i j = Matrix.single (Sum.inl i : ι ⊕ ι) (Sum.inr j) 1 +
      Matrix.single (Sum.inr j) (Sum.inl i) 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [entryHermitianDirection, hermitization, Matrix.single_apply, Matrix.conjTranspose_apply, eq_comm]

theorem entryHermitianDirection_sandwich (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (i j : ι) (s : ℝ) (a b : ι ⊕ ι) :
    (R * (s • entryHermitianDirection i j) * R) a b =
      (s : ℂ) * (R a (Sum.inl i) * R (Sum.inr j) b + R a (Sum.inr j) * R (Sum.inl i) b) := by
  rw [entryHermitianDirection_expansion]
  simp only [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    matrix_single_sandwich_apply, mul_one]
  ring

theorem original_bounded_entry_resolvent_expansion
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) (i j : ι) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ y ∂(laws (i, j)).law, |y| ≤ M) {ξ : ℂ} (hξ : 0 < ξ.im) (a b : ι ⊕ ι) :
    let R := originalProfileResolvent S D ξ
    ‖(∫ x, ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) * R x a b ∂originalFlatEntryMeasure laws) +
      (S i j : ℂ) * (∫ x, R x a (Sum.inl i) * R x (Sum.inr j) b +
        R x a (Sum.inr j) * R x (Sum.inl i) b ∂originalFlatEntryMeasure laws)‖ ≤
        12 * M ^ 3 * S i j * Real.sqrt (S i j) / ξ.im ^ 3 := by
  intro R
  letI : Nonempty ι := ⟨i⟩
  let μ := originalFlatEntryMeasure laws
  let C := (S i j : ℝ) • entryHermitianDirection i j
  let f := fun x : ι × ι → ℝ => ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply _))
  have hRc := originalProfileResolvent_continuous S D hξ.ne'
  have hEval := measurePreserving_eval (fun p => (laws p).law) (i, j)
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ Real.sqrt (S i j) * M := by
    filter_upwards [hEval.quasiMeasurePreserving.ae hBound] with x hx
    simpa only [f, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)] using mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (S i j))
  have hp := bounded_matrix_products_integrable μ f R hf.aestronglyMeasurable hRc.aestronglyMeasurable
    (mul_nonneg (Real.sqrt_nonneg _) hM) (by positivity : 0 ≤ 1 / ξ.im) hfb
    (fun x => originalProfileResolvent_norm_le S D hξ x) C
  have h1 := (matrixEntryCLM a b).integral_comp_comm hp.1
  have h2 := (matrixEntryCLM a b).integral_comp_comm hp.2
  simp only [matrixEntryCLM_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
  have h := original_bounded_entry_resolvent_integration laws S hS D i j hM hBound hξ
  dsimp only at h
  have he : ((∫ x, f x • R x ∂μ) + (∫ x, R x * C * R x ∂μ)) a b =
      (∫ x, f x * R x a b ∂μ) + (∫ x, (R x * C * R x) a b ∂μ) := by
    rw [Matrix.add_apply, ← h1, ← h2]
  have hEntry := (matrix_entry_norm_le_operator
    ((∫ x, f x • R x ∂μ) + (∫ x, R x * C * R x ∂μ)) a b).trans h
  rw [he] at hEntry
  simp_rw [C, entryHermitianDirection_sandwich] at hEntry
  rw [integral_const_mul] at hEntry
  exact hEntry

end PeriodicBands
