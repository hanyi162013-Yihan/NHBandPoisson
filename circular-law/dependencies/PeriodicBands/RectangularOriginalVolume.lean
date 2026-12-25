module

public import PeriodicBands.OriginalOmittedRowProbability

/-! # Original rectangular row tests and compensated positive volume -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix ContinuousLinearMap
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def physicalOriginalMatrix {m w : ℕ} (s : ℝ) (θ : Fin m → Fin w → ℝ)
    (D : Matrix (Fin m) (Fin w) ℂ) (x : Fin m → Fin w → ℝ) : Matrix (Fin m) (Fin w) ℂ :=
  fun i j => physicalOriginalRow s (θ i) (D i) (x i) j

theorem OriginalOrthogonalRowBound.rectangular_row_failure_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) {w k : ℕ} (hw : 0 < w)
    (tags : Fin (k + 1) → Fin w → F) (θ : Fin (k + 1) → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin (k + 1)) (Fin w) ℂ) :
    (Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | ∃ i : Fin (k + 1), ‖greedyProjectionResidual
        (fullOmittedRowProjection (fun i => physicalOriginalRow (w : ℝ) (θ i) (D i)) i x)
        (physicalOriginalRow (w : ℝ) (θ i) (D i) (x i))‖ <
          a * Real.sqrt (((w - k : ℕ) : ℝ) / w)} ≤
      (k + 1 : ℕ) * (3 * Real.exp (-a * (w - k : ℕ))) := by
  classical
  let ν := Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let E := fun i : Fin (k + 1) => {x : Fin (k + 1) → Fin w → ℝ | ‖greedyProjectionResidual
    (fullOmittedRowProjection (fun i => physicalOriginalRow (w : ℝ) (θ i) (D i)) i x)
    (physicalOriginalRow (w : ℝ) (θ i) (D i) (x i))‖ < a * Real.sqrt (((w - k : ℕ) : ℝ) / w)}
  have hEach (i : Fin (k + 1)) : ν.real (E i) ≤ 3 * Real.exp (-a * (w - k : ℕ)) :=
    hSmall.omitted_row_probability hw tags θ hθ D i
  change ν.real {x | ∃ i, x ∈ E i} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hSum

theorem OriginalOrthogonalRowBound.rectangular_compensated_volume_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) (ha : 0 < a) {w k : ℕ} (hw : k < w)
    (tags : Fin (k + 1) → Fin w → F) (θ : Fin (k + 1) → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin (k + 1)) (Fin w) ℂ) :
    (Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | (Matrix.det (physicalOriginalMatrix (w : ℝ) θ D x *
          (physicalOriginalMatrix (w : ℝ) θ D x).conjTranspose)).re <
        Real.exp (2 * (rectangularGraphLogVolume (physicalOriginalMatrix (w : ℝ) θ D x) -
          (k + 1 : ℕ) / 2 * Real.log (1 + 1 / (a * Real.sqrt (((w - k : ℕ) : ℝ) / w)) ^ 2)))} ≤
      (k + 1 : ℕ) * (3 * Real.exp (-a * (w - k : ℕ))) := by
  classical
  have hwPos : 0 < w := lt_of_le_of_lt (Nat.zero_le k) hw
  let row := fun i => physicalOriginalRow (w : ℝ) (θ i) (D i)
  let τ := a * Real.sqrt (((w - k : ℕ) : ℝ) / w)
  have hτ : 0 < τ := mul_pos ha (Real.sqrt_pos.mpr
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hw) (by exact_mod_cast hwPos)))
  let ν := Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) ?_).trans
    (hSmall.rectangular_row_failure_probability hwPos tags θ hθ D)
  intro x hx
  by_contra hNo
  have hDistance : ∀ i : Fin (k + 1), τ ≤ ‖greedyProjectionResidual (fullOmittedRowProjection row i x) (row i (x i))‖ := by
    intro i
    by_contra hi
    exact hNo ⟨i, lt_of_not_ge hi⟩
  let A := physicalOriginalMatrix (w : ℝ) θ D x
  have hGram := separated_row_projections_inverse_gram_bound A
    (fun i => fullOmittedRowProjection row i x)
    (fun i => omittedRowProjection_is_projection row i _)
    (fun i j hij => fullOmittedRowProjection_fixes_other_row row i j hij x) hτ hDistance
  have hTrace : ((A * A.conjTranspose)⁻¹).trace.re ≤ (Fintype.card (Fin (k + 1)) : ℝ) * (1 / τ ^ 2) := by
    simpa only [mul_one_div] using hGram.2
  have hComp := rectangular_volume_inverse_gram_compensation A hGram.1 (by positivity : 0 ≤ 1 / τ ^ 2) hTrace
  have hPos := (RCLike.pos_iff.mp hGram.1.det_pos).1
  change 0 < (A * A.conjTranspose).det.re at hPos
  have hCut := Real.exp_le_exp.mpr (show 2 * (rectangularGraphLogVolume A -
      (Fintype.card (Fin (k + 1)) : ℝ) / 2 * Real.log (1 + 1 / τ ^ 2)) ≤ Real.log (A * A.conjTranspose).det.re from by
    unfold rectangularLogVolume at hComp
    linarith)
  rw [Real.exp_log hPos] at hCut
  simp only [Fintype.card_fin, A, τ] at hCut
  exact not_lt_of_ge hCut hx

end PeriodicBands
