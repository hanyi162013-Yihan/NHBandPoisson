module

public import NHBandPoisson.CrossoverFilteredCoordinateSumMoments
public import NHBandPoisson.CrossoverFilteredAdjacentReadout
public import NHBandPoisson.CrossoverCubicDiagonalWickProjection

/-! Weighted sums of centered real monomials control both moments
of a complex oriented component and moments of its centered pairs. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem integrable_and_integral_norm_sq_crossoverComplexRealSum {J X : Type*}
    [Fintype J] [MeasurableSpace X] {μ : Measure X}
    (c : J → ℂ) (f : J → X → ℝ) (hF : ∀ j, Measurable (f j))
    (hI : ∀ j, Integrable (fun x ↦ (f j x)^2) μ) {B : ℝ}
    (hB : ∀ j, (∫ x, (f j x)^2 ∂μ) ≤ B) :
    Integrable (fun x ↦ ‖∑ j, c j * (f j x : ℂ)‖^2) μ ∧
    (∫ x, ‖∑ j, c j * (f j x : ℂ)‖^2 ∂μ) ≤
      (Fintype.card J : ℝ) * (∑ j, ‖c j‖^2) * B := by
  classical
  let E (x : X) := ‖∑ j, c j * (f j x : ℂ)‖^2
  let G (x : X) := (Fintype.card J : ℝ) * ∑ j, ‖c j‖^2 * (f j x)^2
  have hEG (x : X) : E x ≤ G x := by
    unfold E G
    calc
      _ ≤ (∑ j, ‖c j * (f j x : ℂ)‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := by
        simpa only [Finset.card_univ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J)) (f := fun j ↦ ‖c j * (f j x : ℂ)‖))
  have hE : Measurable E := by
    apply Measurable.pow_const
    exact (Finset.measurable_sum _ fun j _ ↦
      (Complex.continuous_ofReal.measurable.comp (hF j)).const_mul _).norm
  have hG : Integrable G μ := (integrable_finsetSum _ fun j _ ↦ (hI j).const_mul _).const_mul _
  have hIE : Integrable E μ := hG.mono' hE.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    have hn : 0 ≤ E x := sq_nonneg _
    simpa only [Real.norm_of_nonneg hn] using hEG x)
  refine ⟨hIE, (integral_mono hIE hG hEG).trans ?_⟩
  simp only [G, integral_const_mul, integral_finsetSum _ (fun j _ ↦ (hI j).const_mul _)]
  rw [mul_assoc, Finset.sum_mul]
  gcongr
  exact hB _

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
local notation "μ[" J "," I "]" => Measure.pi (fun _ : J × I ↦ gaussianReal 0 1)

theorem measurable_sum_crossoverCenteredFilteredCoordinateMonomial {d : ℕ}
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ → ℝ) (a : Fin d → ℕ) (u : Fin d → I) :
    Measurable (fun x : J × I → ℝ ↦ ∑ i, crossoverCenteredFilteredCoordinateMonomial e T w a u i x) := by
  apply Finset.measurable_sum
  intro i _
  change Measurable (fun x : J × I → ℝ ↦ crossoverCenteredFilteredCoordinateMonomial e T w a u i x)
  simp_rw [crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean]
  unfold crossoverFilteredCoordinate crossoverFilteredInnovation
  fun_prop

theorem integrable_and_integral_norm_sq_crossoverComplexCenteredFilteredSum {d : ℕ}
    {S : Type*} [Fintype S] (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ → ℝ)
    (a : S → Fin d → ℕ) (u : S → Fin d → I) (c : S → ℂ) :
    let f (s : S) (x : J × I → ℝ) := (∑ i, crossoverCenteredFilteredCoordinateMonomial e T w (a s) (u s) i x)
    let F (x : J × I → ℝ) := ∑ s, c s * (f s x : ℂ)
    Integrable (fun x ↦ ‖F x‖^2) μ[J,I] ∧
    (∫ x, ‖F x‖^2 ∂μ[J,I]) ≤ (Fintype.card S : ℝ) * (∑ s, ‖c s‖^2) *
      ((Fintype.card J : ℝ) * crossoverCyclicMonomialVarianceBound d * (∑ j ∈ T, |w j|)^(2*d)) := by
  intro f F
  exact integrable_and_integral_norm_sq_crossoverComplexRealSum c f
    (fun s ↦ measurable_sum_crossoverCenteredFilteredCoordinateMonomial e T w (a s) (u s))
    (fun s ↦ integrable_sq_sum_crossoverCenteredFilteredCoordinateMonomial e T w (a s) (u s))
    (fun s ↦ integral_sq_sum_crossoverCenteredFilteredCoordinateMonomial_le e T w (a s) (u s))

end NHBandPoisson
