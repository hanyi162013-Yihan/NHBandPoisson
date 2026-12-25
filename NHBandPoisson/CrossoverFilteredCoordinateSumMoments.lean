module

public import NHBandPoisson.CrossoverCoordinateFilteredPolynomial

/-! Cyclic sums of centered local real coordinate products have the
same linear-in-length second moment bound for all readout labels. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
local notation "μ" => Measure.pi (fun _ : J × I ↦ gaussianReal 0 1)

theorem integrable_crossoverCenteredFilteredCoordinateMonomial_mul {d : ℕ}
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ → ℝ)
    (a b : Fin d → ℕ) (u v : Fin d → I) (i j : J) :
    Integrable (fun x : J × I → ℝ ↦ crossoverCenteredFilteredCoordinateMonomial e T w a u i x *
      crossoverCenteredFilteredCoordinateMonomial e T w b v j x) μ := by
  simp only [crossoverCenteredFilteredCoordinateMonomial]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ ?_
  simp only [mul_mul_mul_comm (∏ k, w (s k).val) _ (∏ k, w (t k).val) _]
  exact (integrable_crossoverCenteredInnovationMonomial_mul
    (fun k ↦ ((e ^ ((s k).val + a k)) i, u k))
    (fun k ↦ ((e ^ ((t k).val + b k)) j, v k))).const_mul _

theorem integrable_sq_sum_crossoverCenteredFilteredCoordinateMonomial {d : ℕ}
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ → ℝ) (a : Fin d → ℕ) (u : Fin d → I) :
    Integrable (fun x : J × I → ℝ ↦ (∑ i, crossoverCenteredFilteredCoordinateMonomial e T w a u i x)^2) μ := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_crossoverCenteredFilteredCoordinateMonomial_mul e T w a a u u i j

theorem integral_sq_sum_crossoverCenteredFilteredCoordinateMonomial_le {d : ℕ}
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ → ℝ) (a : Fin d → ℕ) (u : Fin d → I) :
    (∫ x : J × I → ℝ, (∑ i, crossoverCenteredFilteredCoordinateMonomial e T w a u i x)^2 ∂μ) ≤
      (Fintype.card J : ℝ) * crossoverCyclicMonomialVarianceBound d * (∑ j ∈ T, |w j|)^(2*d) := by
  have h := integral_sq_crossoverCenteredFilteredCoordinatePolynomialSum_le (Finset.univ : Finset Unit)
    e T w (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ 1) Finset.univ
  simpa [mul_pow, ← pow_mul, Nat.mul_comm d 2] using h

theorem crossoverFilteredCoordinateMonomialMean_one
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ → ℝ) (a : Fin 1 → ℕ) (u : Fin 1 → I) (i : J) :
    crossoverFilteredCoordinateMonomialMean e T w a u i = 0 := by
  unfold crossoverFilteredCoordinateMonomialMean
  apply Finset.sum_eq_zero
  intro j _
  suffices h : crossoverInnovationMonomialMean (fun k ↦ ((e ^ ((j k).val + a k)) i, u k)) = 0 by rw [h, mul_zero]
  rw [← integral_crossoverInnovationMonomial]
  simp only [crossoverInnovationMonomial_eq_prod, Fin.prod_univ_one]
  let p : J × I := ((e ^ ((j 0).val + a 0)) i, u 0)
  let ev : (J × I → ℝ) → ℝ := fun x ↦ x p
  have h := (measurePreserving_eval (fun _ : J × I ↦ gaussianReal 0 1) p)
  have hi : (∫ y : ℝ, id y ∂Measure.map ev μ) = ∫ x, ev x ∂μ :=
    integral_map h.measurable.aemeasurable measurable_id.aestronglyMeasurable
  rw [show Measure.map ev μ = gaussianReal 0 1 from h.map_eq] at hi
  exact hi.symm.trans integral_id_gaussianReal

end NHBandPoisson
