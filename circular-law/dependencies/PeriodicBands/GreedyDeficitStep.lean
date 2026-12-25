module

public import PeriodicBands.GreedyDeficitPotential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # One actual probability-law step of the greedy deficit potential

A rejection leaves the deficit unchanged; an accepted row lowers it by one.
The conditional rejection estimate is an explicit input to this generic
probability lemma, to be supplied by the original-law geometric estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem probability_integral_two_constants {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (a b : ℝ) :
    Integrable (E.piecewise (fun _ => a) (fun _ => b)) μ ∧
      (∫ x, E.piecewise (fun _ => a) (fun _ => b) x ∂μ) = μ.real E * a + (1 - μ.real E) * b := by
  classical
  refine ⟨Integrable.piecewise hE.nullMeasurableSet (integrable_const _) (integrable_const _), ?_⟩
  rw [integral_piecewise hE (integrable_const _).integrableOn (integrable_const _).integrableOn]
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  have hCompl : μ.real Eᶜ = 1 - μ.real E := by
    have h := measureReal_add_measureReal_compl (μ := μ) hE
    rw [probReal_univ] at h
    linarith
  change μ.real E * a + μ.real Eᶜ * b = _
  rw [hCompl]

theorem greedy_deficit_probability_step {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : 0 < t) (htp : t * p < 1)
    (d : ℕ) (hReject : μ.real E ≤ p ^ d) :
    Integrable (E.piecewise (fun _ => greedyDeficitPotential p t d)
      (fun _ => greedyDeficitPotential p t (d - 1))) μ ∧
      (∫ x, E.piecewise (fun _ => greedyDeficitPotential p t d)
        (fun _ => greedyDeficitPotential p t (d - 1)) x ∂μ) ≤ (1 / t) * greedyDeficitPotential p t d := by
  classical
  have hFormula := probability_integral_two_constants μ E hE
    (greedyDeficitPotential p t d) (greedyDeficitPotential p t (d - 1))
  refine ⟨hFormula.1, ?_⟩
  rw [hFormula.2]
  cases d with
  | zero => simp [greedyDeficitPotential]
  | succ r =>
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      greedyDeficitPotential_one_step hp0 hp1 ht htp r measureReal_nonneg hReject

end PeriodicBands
