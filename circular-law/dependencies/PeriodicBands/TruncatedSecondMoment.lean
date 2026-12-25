module

public import PeriodicBands.RealEntryLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Second-moment truncation without a fourth-moment assumption

The bounded square has variance at most the truncation level. Its excess
has expectation tending to zero for the actual original law. Finite sums
give a common vanishing tail budget for a finite law family.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def truncatedSquare (b x : ℝ) : ℝ := min (x ^ 2) b

def excessSquare (b x : ℝ) : ℝ := x ^ 2 - truncatedSquare b x

theorem truncatedSquare_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : 0 ≤ truncatedSquare b x :=
  le_min (sq_nonneg x) hb

theorem truncatedSquare_le_level (b x : ℝ) : truncatedSquare b x ≤ b := min_le_right _ _

theorem truncatedSquare_le_square (b x : ℝ) : truncatedSquare b x ≤ x ^ 2 := min_le_left _ _

theorem excessSquare_nonneg (b x : ℝ) : 0 ≤ excessSquare b x :=
  sub_nonneg.mpr (truncatedSquare_le_square b x)

theorem excessSquare_le_square {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : excessSquare b x ≤ x ^ 2 :=
  sub_le_self _ (truncatedSquare_nonneg hb x)

theorem truncatedSquare_continuous (b : ℝ) : Continuous (truncatedSquare b) := by
  change Continuous (fun x : ℝ => min (x ^ 2) b)
  fun_prop

theorem excessSquare_continuous (b : ℝ) : Continuous (excessSquare b) := by
  exact (continuous_id.pow 2).sub (truncatedSquare_continuous b)

theorem truncatedSquare_sq_bound {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    truncatedSquare b x ^ 2 ≤ b * x ^ 2 := by
  have h0 := truncatedSquare_nonneg hb x
  have h1 := truncatedSquare_le_level b x
  have h2 := truncatedSquare_le_square b x
  nlinarith

theorem RealEntryLaw.truncatedSquare_memLp (L : RealEntryLaw) {b : ℝ} (hb : 0 ≤ b) :
    MemLp (truncatedSquare b) 2 L.law := by
  apply MemLp.of_bound (truncatedSquare_continuous b).measurable.aestronglyMeasurable b
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (truncatedSquare_nonneg hb x)]
    exact truncatedSquare_le_level b x)

theorem RealEntryLaw.truncatedSquare_expectation_le_one (L : RealEntryLaw) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x, truncatedSquare b x ∂L.law) ≤ 1 := by
  rw [← L.variance]
  exact integral_mono ((L.truncatedSquare_memLp hb).integrable (by norm_num)) L.square_integrable
    (truncatedSquare_le_square b)

theorem RealEntryLaw.truncatedSquare_variance_bound (L : RealEntryLaw) {b : ℝ} (hb : 0 ≤ b) :
    ProbabilityTheory.variance (truncatedSquare b) L.law ≤ b := by
  have hLp := L.truncatedSquare_memLp hb
  have hSqInt : Integrable (fun x => truncatedSquare b x ^ 2) L.law :=
    (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  have h := integral_mono hSqInt (L.square_integrable.const_mul b) (truncatedSquare_sq_bound hb)
  rw [integral_const_mul, L.variance, mul_one] at h
  exact (variance_le_expectation_sq hLp.aestronglyMeasurable).trans h

theorem RealEntryLaw.excessSquare_integrable (L : RealEntryLaw) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (excessSquare b) L.law :=
  L.square_integrable.sub ((L.truncatedSquare_memLp hb).integrable (by norm_num))

def secondMomentExcess (L : RealEntryLaw) (w : ℕ) : ℝ := ∫ x, excessSquare w x ∂L.law

theorem secondMomentExcess_nonneg (L : RealEntryLaw) (w : ℕ) : 0 ≤ secondMomentExcess L w :=
  integral_nonneg (excessSquare_nonneg w)

theorem excessSquare_tendsto_zero (x : ℝ) :
    Tendsto (fun w : ℕ => excessSquare w x) atTop (𝓝 0) := by
  have hEq : (fun w : ℕ => excessSquare w x) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (⌈x ^ 2⌉₊)] with w hw
    have hx : x ^ 2 ≤ (w : ℝ) := (Nat.le_ceil (x ^ 2)).trans (by exact_mod_cast hw)
    simp [excessSquare, truncatedSquare, min_eq_left hx]
  exact (tendsto_congr' hEq).2 tendsto_const_nhds

theorem secondMomentExcess_tendsto_zero (L : RealEntryLaw) :
    Tendsto (secondMomentExcess L) atTop (𝓝 0) := by
  change Tendsto (fun w : ℕ => ∫ x, excessSquare w x ∂L.law) atTop (𝓝 0)
  have h := tendsto_integral_of_dominated_convergence (μ := L.law) (fun x : ℝ => x ^ 2)
    (fun w => (excessSquare_continuous w).measurable.aestronglyMeasurable) L.square_integrable
    (fun w => ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (excessSquare_nonneg w x)]
      exact excessSquare_le_square (by positivity : (0 : ℝ) ≤ w) x))
    (ae_of_all _ excessSquare_tendsto_zero)
  simpa only [integral_zero] using h

def familySecondMomentExcess {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (w : ℕ) : ℝ :=
  ∑ f, secondMomentExcess (laws f) w

theorem secondMomentExcess_le_family {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (f : F) (w : ℕ) :
    secondMomentExcess (laws f) w ≤ familySecondMomentExcess laws w := by
  exact Finset.single_le_sum (fun j _ => secondMomentExcess_nonneg (laws j) w) (Finset.mem_univ f)

theorem familySecondMomentExcess_tendsto_zero {F : Type*} [Fintype F] (laws : F → RealEntryLaw) :
    Tendsto (familySecondMomentExcess laws) atTop (𝓝 0) := by
  change Tendsto (fun w : ℕ => ∑ f, secondMomentExcess (laws f) w) atTop (𝓝 0)
  simpa [familySecondMomentExcess] using tendsto_finset_sum Finset.univ
    (fun f _ => secondMomentExcess_tendsto_zero (laws f))

end PeriodicBands
