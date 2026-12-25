module

public import PeriodicBands.RealEntryLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The finite-second-moment remainder budget in C.32--C.33

Only the original integrable square is used for domination. Absolute values
in the scale parameter permit an ordinary two-sided limit at zero. Finite
families admit one common vanishing budget, uniformly over every law pattern.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def lindebergSquare (t x : ℝ) : ℝ := x ^ 2 * min 1 (|t| * |x|)

theorem lindebergSquare_nonneg (t x : ℝ) : 0 ≤ lindebergSquare t x := by
  unfold lindebergSquare
  positivity

theorem lindebergSquare_le_square (t x : ℝ) : lindebergSquare t x ≤ x ^ 2 := by
  exact (mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (|t| * |x|)) (sq_nonneg x)).trans_eq (mul_one _)

theorem lindebergSquare_continuous (t : ℝ) : Continuous (lindebergSquare t) := by
  unfold lindebergSquare
  fun_prop

theorem lindebergSquare_tendsto_zero (x : ℝ) :
    Tendsto (fun t => lindebergSquare t x) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun t => lindebergSquare t x) 0 := by unfold lindebergSquare; fun_prop
  simpa only [lindebergSquare, abs_zero, zero_mul, min_eq_right zero_le_one, mul_zero] using h.tendsto

def lindebergMoment (L : RealEntryLaw) (t : ℝ) : ℝ := ∫ x, lindebergSquare t x ∂L.law

theorem lindebergSquare_integrable (L : RealEntryLaw) (t : ℝ) : Integrable (lindebergSquare t) L.law :=
  L.square_integrable.mono_nonneg (lindebergSquare_continuous t).measurable.aestronglyMeasurable
    (ae_of_all L.law (lindebergSquare_nonneg t)) (ae_of_all L.law (lindebergSquare_le_square t))

theorem lindebergMoment_nonneg (L : RealEntryLaw) (t : ℝ) : 0 ≤ lindebergMoment L t :=
  integral_nonneg (lindebergSquare_nonneg t)

theorem lindebergMoment_le_one (L : RealEntryLaw) (t : ℝ) : lindebergMoment L t ≤ 1 := by
  rw [← L.variance]
  exact integral_mono (lindebergSquare_integrable L t) L.square_integrable (lindebergSquare_le_square t)

theorem lindebergMoment_tendsto_zero (L : RealEntryLaw) :
    Tendsto (lindebergMoment L) (nhds 0) (nhds 0) := by
  change Tendsto (fun t => ∫ x, lindebergSquare t x ∂L.law) (nhds 0) (nhds 0)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := L.law) (f := fun _ : ℝ => (0 : ℝ))
    (fun x : ℝ => x ^ 2)
    (Eventually.of_forall (fun t => (lindebergSquare_continuous t).measurable.aestronglyMeasurable))
    (Eventually.of_forall (fun t => ae_of_all L.law (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lindebergSquare_nonneg t x)]
      exact lindebergSquare_le_square t x)))
    L.square_integrable (ae_of_all L.law lindebergSquare_tendsto_zero)
  simpa only [integral_zero, lindebergMoment] using h

def familyLindebergBudget {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (t : ℝ) : ℝ :=
  ∑ f, lindebergMoment (laws f) t

theorem familyLindebergBudget_nonneg {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (t : ℝ) :
    0 ≤ familyLindebergBudget laws t := Finset.sum_nonneg (fun f _ => lindebergMoment_nonneg _ _)

theorem lindebergMoment_le_family {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (f : F) (t : ℝ) :
    lindebergMoment (laws f) t ≤ familyLindebergBudget laws t :=
  Finset.single_le_sum (fun g _ => lindebergMoment_nonneg (laws g) t) (Finset.mem_univ f)

theorem familyLindebergBudget_tendsto_zero {F : Type*} [Fintype F] (laws : F → RealEntryLaw) :
    Tendsto (familyLindebergBudget laws) (nhds 0) (nhds 0) := by
  change Tendsto (fun t => ∑ f, lindebergMoment (laws f) t) (nhds 0) (nhds 0)
  simpa only [Finset.sum_const_zero, familyLindebergBudget] using tendsto_finset_sum Finset.univ
    (fun f _ => lindebergMoment_tendsto_zero (laws f))

theorem finite_family_C33_remainder_tendsto_zero {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    {η : ℝ} (hη : 0 < η) (C : ℝ) :
    Tendsto (fun ε : ℝ => C / η ^ 2 * familyLindebergBudget laws (Real.sqrt ε / η))
      (nhds 0) (nhds 0) := by
  have hScale : Tendsto (fun ε : ℝ => Real.sqrt ε / η) (nhds 0) (nhds 0) := by
    have h : Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
    simpa only [zero_div] using h.div_const η
  simpa only [mul_zero, Function.comp_def] using ((familyLindebergBudget_tendsto_zero laws).comp hScale).const_mul (C / η ^ 2)

end PeriodicBands
