module

public import PeriodicBands.ComplexIntrinsicScaleArea
public import PeriodicBands.MatrixAreaLogReturnJoint

/-! # C.10 failure probabilities imply complex probability-times-area logarithmic return -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem complex_family_area_log_return_of_C10_failure_bound
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    {s : Set ℂ} (hsMeas : MeasurableSet s) (hs : volume s ≠ ⊤)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hR : 0 ≤ R) (hContain : s ⊆ Metric.closedBall (0 : ℂ) R)
    (v : ℕ → ℕ → ℕ) (r a d : ℕ)
    (e : (n : ℕ) → VariableBlockIndex (v n) r ≃ Fin (P.size n))
    {K : ℝ} (hK : 1 ≤ K) (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp : Tendsto p atTop (nhds 0))
    (hProb : ∀ n, ∀ᵐ z ∂volume.restrict s,
      (complexFlatEntryMeasure (fun q => laws (tags n q))).real
        {x | complexVarianceProfileMatrix (P.S n) 0 x - Matrix.scalar (Fin (P.size n)) z ∈
          FiniteMatrixSpectralFailure (v n) r a d K (e n)} ≤ p n) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop,
        (∫⁻ y : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
          extendedEmpiricalNegativeLogTail (P.size n) δ
            (fun j => matrixSingularValues (complexVarianceProfileMatrix (P.S n) 0 y.1 -
              Matrix.scalar (Fin (P.size n)) y.2) (P.size n - j - 1))
          ∂(complexFlatEntryMeasure (fun q => laws (tags n q))).prod (volume.restrict s)) < ENNReal.ofReal ε := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hTotal (n : ℕ) : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by
    rw [P.total_variance, one_mul]
  let A := fun n (y : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ) =>
    complexVarianceProfileMatrix (P.S n) 0 y.1 - Matrix.scalar (Fin (P.size n)) y.2
  have hA (n : ℕ) : Measurable (A n) := by
    haveI := P.nonempty n
    exact ((complexVarianceProfileMatrix_measurable (P.S n) 0).comp measurable_fst).sub
      ((matrix_scalar_measurable (ι := Fin (P.size n))).comp measurable_snd)
  have hScale (n : ℕ) := complex_profile_finiteScale_area_budget (P.positive n)
    (fun q => laws (tags n q)) (P.S n) (P.nonneg n) (v n) r (e n) (hTotal n) s hs
  have hTail := matrix_area_logarithmic_return_joint_C11
    (fun n => complexFlatEntryMeasure (fun q => laws (tags n q))) (volume.restrict s)
    P.size (fun n => P.positive n) v r a d e A hA hK
    (planarSquareLogBudget_nonneg s (by norm_num : (0 : ℝ) ≤ 1))
    (by positivity : (0 : ℝ) ≤ volume.real s * (2 + 2 * (1 : ℝ))) p hp0 hp hProb
    (fun n => (hScale n).1) (fun n => (hScale n).2)
    (fun n => complex_uniform_extended_square_log_budget_matrix_minus_shift (P.positive n)
      (fun q => laws (tags n q)) (P.S n) (P.nonneg n) (hTotal n) s hs hz2)
  exact hTail

end PeriodicBands
