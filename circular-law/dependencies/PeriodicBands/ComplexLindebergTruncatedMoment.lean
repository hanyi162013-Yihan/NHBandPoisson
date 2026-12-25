module

public import PeriodicBands.ComplexEntryCoordinateCovariance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The finite-second-moment remainder budget in C.32--C.33

Only the original integrable square is used for domination. Absolute values
in the scale parameter permit an ordinary two-sided limit at zero. Finite
families admit one common vanishing budget, uniformly over every law pattern.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem complex_lindeberg_norm_square_integrable (L : CenteredUnitLaw) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) L.law := by
  have hN : MemLp (fun z : ℂ => ‖z‖) 2 L.law := L.memLp.norm
  exact (hN.integrable_mul hN).congr (ae_of_all _ (fun z => (pow_two ‖z‖).symm))

def complexLindebergSquare (t : ℝ) (x : ℂ) : ℝ := ‖x‖ ^ 2 * min 1 (|t| * ‖x‖)

theorem complex_lindebergSquare_nonneg (t : ℝ) (x : ℂ) : 0 ≤ complexLindebergSquare t x := by
  unfold complexLindebergSquare
  positivity

theorem complex_lindebergSquare_le_square (t : ℝ) (x : ℂ) : complexLindebergSquare t x ≤ ‖x‖ ^ 2 := by
  exact (mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (|t| * ‖x‖)) (sq_nonneg ‖x‖)).trans_eq (mul_one _)

theorem complex_lindebergSquare_continuous (t : ℝ) : Continuous (complexLindebergSquare t) := by
  unfold complexLindebergSquare
  fun_prop

theorem complex_lindebergSquare_tendsto_zero (x : ℂ) :
    Tendsto (fun t => complexLindebergSquare t x) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun t => complexLindebergSquare t x) 0 := by unfold complexLindebergSquare; fun_prop
  simpa only [complexLindebergSquare, abs_zero, zero_mul, min_eq_right zero_le_one, mul_zero] using h.tendsto

def complexLindebergMoment (L : CenteredUnitLaw) (t : ℝ) : ℝ := ∫ x, complexLindebergSquare t x ∂L.law

theorem complex_lindebergSquare_integrable (L : CenteredUnitLaw) (t : ℝ) : Integrable (complexLindebergSquare t) L.law :=
  (complex_lindeberg_norm_square_integrable L).mono_nonneg (complex_lindebergSquare_continuous t).measurable.aestronglyMeasurable
    (ae_of_all L.law (complex_lindebergSquare_nonneg t)) (ae_of_all L.law (complex_lindebergSquare_le_square t))

theorem complex_lindebergMoment_nonneg (L : CenteredUnitLaw) (t : ℝ) : 0 ≤ complexLindebergMoment L t :=
  integral_nonneg (complex_lindebergSquare_nonneg t)

theorem complex_lindebergMoment_le_one (L : CenteredUnitLaw) (t : ℝ) : complexLindebergMoment L t ≤ 1 := by
  rw [← L.variance]
  exact integral_mono (complex_lindebergSquare_integrable L t) (complex_lindeberg_norm_square_integrable L) (complex_lindebergSquare_le_square t)

theorem complex_lindebergMoment_tendsto_zero (L : CenteredUnitLaw) :
    Tendsto (complexLindebergMoment L) (nhds 0) (nhds 0) := by
  change Tendsto (fun t => ∫ x, complexLindebergSquare t x ∂L.law) (nhds 0) (nhds 0)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := L.law) (f := fun _ : ℂ => (0 : ℝ))
    (fun x : ℂ => ‖x‖ ^ 2)
    (Eventually.of_forall (fun t => (complex_lindebergSquare_continuous t).measurable.aestronglyMeasurable))
    (Eventually.of_forall (fun t => ae_of_all L.law (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (complex_lindebergSquare_nonneg t x)]
      exact complex_lindebergSquare_le_square t x)))
    (complex_lindeberg_norm_square_integrable L) (ae_of_all L.law complex_lindebergSquare_tendsto_zero)
  simpa only [integral_zero, complexLindebergMoment] using h

def complexFamilyLindebergBudget {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw) (t : ℝ) : ℝ :=
  ∑ f, complexLindebergMoment (laws f) t

theorem complex_familyLindebergBudget_nonneg {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw) (t : ℝ) :
    0 ≤ complexFamilyLindebergBudget laws t := Finset.sum_nonneg (fun f _ => complex_lindebergMoment_nonneg _ _)

theorem complex_lindebergMoment_le_family {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw) (f : F) (t : ℝ) :
    complexLindebergMoment (laws f) t ≤ complexFamilyLindebergBudget laws t :=
  Finset.single_le_sum (fun g _ => complex_lindebergMoment_nonneg (laws g) t) (Finset.mem_univ f)

theorem complex_familyLindebergBudget_tendsto_zero {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw) :
    Tendsto (complexFamilyLindebergBudget laws) (nhds 0) (nhds 0) := by
  change Tendsto (fun t => ∑ f, complexLindebergMoment (laws f) t) (nhds 0) (nhds 0)
  simpa only [Finset.sum_const_zero, complexFamilyLindebergBudget] using tendsto_finset_sum Finset.univ
    (fun f _ => complex_lindebergMoment_tendsto_zero (laws f))

theorem complex_finite_family_C33_remainder_tendsto_zero {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw)
    {η : ℝ} (hη : 0 < η) (C : ℝ) :
    Tendsto (fun ε : ℝ => C / η ^ 2 * complexFamilyLindebergBudget laws (Real.sqrt ε / η))
      (nhds 0) (nhds 0) := by
  have hScale : Tendsto (fun ε : ℝ => Real.sqrt ε / η) (nhds 0) (nhds 0) := by
    have h : Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
    simpa only [zero_div] using h.div_const η
  simpa only [mul_zero, Function.comp_def] using ((complex_familyLindebergBudget_tendsto_zero laws).comp hScale).const_mul (C / η ^ 2)

end PeriodicBands
