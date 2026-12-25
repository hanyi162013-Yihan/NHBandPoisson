module

public import PeriodicBands.ExtendedAreaLogReturn
public import PeriodicBands.FiniteScaleIntegrability
public import PeriodicBands.ProbabilityAreaBudgets

/-! # Lemma C.11 for actual matrices and pointwise C.10 probability bounds

The parameter measure may be planar area restricted to a disk. Constants are
uniform in that parameter. The conclusion is the expected area integral of
the genuine extended small-singular-value loss.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem matrix_area_logarithmic_return_C11
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (v : ℕ → ℕ → ℕ) (r a d : ℕ) (e : (n : ℕ) → VariableBlockIndex (v n) r ≃ Fin (M n))
    (A : (n : ℕ) → Ω n × Z → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hA : ∀ n, Measurable (A n))
    {K Q R : ℝ} (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp : Tendsto p atTop (nhds 0))
    (hProb : ∀ n z, (μ n).real {x | A n (x, z) ∈ FiniteMatrixSpectralFailure (v n) r a d K (e n)} ≤ p n)
    (hHInt : ∀ n z, Integrable (fun x => finiteMatrixScale (v n) r (e n) (A n (x, z)) ^ 2) (μ n))
    (hMoment : ∀ n z, (∫ x, finiteMatrixScale (v n) r (e n) (A n (x, z)) ^ 2 ∂μ n) ≤ R)
    (hSquare : ∀ n, (∫⁻ y, extendedEmpiricalNegativeLog (M n)
      (fun j => matrixSingularValues (A n y) (M n - j - 1)) ^ 2 ∂((μ n).prod ν)) ≤ ENNReal.ofReal Q) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop,
        (∫⁻ x, ∫⁻ z, extendedEmpiricalNegativeLogTail (M n) δ
          (fun j => matrixSingularValues (A n (x, z)) (M n - j - 1)) ∂ν ∂μ n) < ENNReal.ofReal ε := by
  let s := fun n (y : Ω n × Z) j => matrixSingularValues (A n y) (M n - j - 1)
  let H := fun n (y : Ω n × Z) => finiteMatrixScale (v n) r (e n) (A n y)
  let E := fun n => {y | A n y ∈ FiniteMatrixSpectralFailure (v n) r a d K (e n)}
  have hs (n : ℕ) (j : ℕ) (_ : j < M n) : Measurable (fun y => s n y j) :=
    (matrix_singular_measurable _).comp (hA n)
  have hs0 (n : ℕ) (y : Ω n × Z) (j : ℕ) (_ : j < M n) : 0 ≤ s n y j :=
    (A n y).toEuclideanLin.singularValues_nonneg _
  have hEMeas (n : ℕ) : MeasurableSet (E n) :=
    (hA n) (finiteMatrixSpectralFailure_measurableSet (v n) r a d K (e n))
  have hHMeas (n : ℕ) : Measurable (H n) :=
    (finiteMatrixScale_measurable (v n) r (e n)).comp (hA n)
  have hJointMoment (n : ℕ) : Integrable (fun y => H n y ^ 2) ((μ n).prod ν) ∧
      (∫ y, H n y ^ 2 ∂((μ n).prod ν)) ≤ ν.real Set.univ * R :=
    probability_times_area_integral_bound (μ n) ν (fun y => H n y ^ 2)
      ((hHMeas n).pow_const 2) (fun y => sq_nonneg _) (hHInt n) hR (hMoment n)
  have hMass (n : ℕ) : ((μ n).prod ν).real Set.univ ≤ ν.real Set.univ := by
    have h := measureReal_prod_prod (μ := μ n) (ν := ν) (Set.univ : Set (Ω n)) (Set.univ : Set Z)
    simpa only [Set.univ_prod_univ, probReal_univ, one_mul] using h.le
  have hJointProb (n : ℕ) : ((μ n).prod ν).real (E n) ≤ ν.real Set.univ * p n :=
    probability_times_area_failed_event (μ n) ν (hEMeas n) (hp0 n) (hProb n)
  have hReturn := extended_area_logarithmic_return_of_spectral_bounds
    (fun n => (μ n).prod ν) M hM a d s hs hs0 H (fun n => (hJointMoment n).1) E hEMeas
    hK hQ (mul_nonneg measureReal_nonneg hR) measureReal_nonneg
    (fun n => ν.real Set.univ * p n) (by simpa only [mul_zero] using hp.const_mul (ν.real Set.univ))
    hMass hJointProb hSquare (fun n => (hJointMoment n).2)
    (fun n y _ => finiteMatrixScale_ge_one (v n) r (e n) (A n y))
    (fun n y hy => finite_spectral_success_least_floor (v n) r a d K (e n) (A n y) hy)
    (fun n y hy => finite_spectral_success_quantile (hM n) (v n) r a d K (e n) (A n y) hy)
  intro ε hε
  obtain ⟨δ₀, hδ₀, hTail⟩ := hReturn ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hCut
  filter_upwards [hTail δ hδ hCut] with n hn
  have hTailMeas := extendedEmpiricalNegativeLogTail_measurable (M n) δ (s n) (hs n)
  rw [← lintegral_prod _ hTailMeas.aemeasurable]
  exact hn

end PeriodicBands
