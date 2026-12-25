module

public import PeriodicBands.FairProductSmallBall
public import EllipticLaw.Appendix.IndependentCoordinateMaps
public import Mathlib.Analysis.Convex.Integral

/-! # Fair-selector exponential decoupling of an off-diagonal quadratic form

The selector averaging is on its actual independent fair-bit product law.
The algebraic average is exactly one quarter of the off-diagonal sum;
Jensen's inequality supplies the exponential decoupling step in (C.17).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem fair_directed_pair_expectation {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∫ σ : ι → Bool, EllipticLaw.bernoulliBit (σ i) * (1 - EllipticLaw.bernoulliBit (σ j))
      ∂EllipticLaw.subsetSamplingMeasure fairChoiceParameter) = if i = j then 0 else 1 / 4 := by
  by_cases hij : i = j
  · subst j
    have hZero : (fun σ : ι → Bool => EllipticLaw.bernoulliBit (σ i) *
        (1 - EllipticLaw.bernoulliBit (σ i))) = fun _ => (0 : ℝ) := by
      funext σ
      cases σ i <;> norm_num [EllipticLaw.bernoulliBit]
    rw [hZero, integral_zero, if_pos rfl]
  · rw [if_neg hij]
    have hmp := EllipticLaw.measurePreserving_two_evaluations
      (fun _ : ι => bernoulliMeasure true false fairChoiceParameter) i j hij
    have h := EllipticLaw.integral_comp_measurePreserving hmp
      (g := fun z : Bool × Bool => EllipticLaw.bernoulliBit z.1 * (1 - EllipticLaw.bernoulliBit z.2))
      (measurable_of_finite _).aestronglyMeasurable
    apply h.trans
    rw [integral_prod_mul EllipticLaw.bernoulliBit (fun b : Bool => 1 - EllipticLaw.bernoulliBit b)]
    norm_num [integral_bernoulliMeasure, EllipticLaw.bernoulliBit, fairChoiceParameter,
      unitInterval.toNNReal, unitInterval.symm]

def offDiagonalSum {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else Q i j

def selectorCrossSum {ι : Type*} [Fintype ι] (Q : ι → ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∑ i, ∑ j, EllipticLaw.bernoulliBit (σ i) * (1 - EllipticLaw.bernoulliBit (σ j)) * Q i j

theorem selectorCrossSum_expectation {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → ι → ℝ) :
    (∫ σ, selectorCrossSum Q σ ∂EllipticLaw.subsetSamplingMeasure fairChoiceParameter) =
      (1 / 4 : ℝ) * offDiagonalSum Q := by
  have hInt (f : (ι → Bool) → ℝ) : Integrable f (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) :=
    (MemLp.of_discrete (p := (1 : ENNReal))).integrable (by norm_num)
  simp only [selectorCrossSum]
  rw [integral_finsetSum _ (fun i _ => hInt _)]
  simp_rw [integral_finsetSum _ (fun j _ => hInt _), integral_mul_const, fair_directed_pair_expectation]
  simp only [offDiagonalSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem offDiagonal_exponential_fair_decoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → ι → ℝ) (t : ℝ) :
    Real.exp (t * offDiagonalSum Q) ≤
      ∫ σ, Real.exp ((4 * t) * selectorCrossSum Q σ)
        ∂EllipticLaw.subsetSamplingMeasure fairChoiceParameter := by
  have hInt (f : (ι → Bool) → ℝ) : Integrable f (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) :=
    (MemLp.of_discrete (p := (1 : ENNReal))).integrable (by norm_num)
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) (fun σ => Set.mem_univ ((4 * t) * selectorCrossSum Q σ)))
    (hInt (fun σ => (4 * t) * selectorCrossSum Q σ)) (hInt (fun σ => Real.exp ((4 * t) * selectorCrossSum Q σ)))
  rw [integral_const_mul, selectorCrossSum_expectation] at h
  convert h using 1
  congr 1
  ring

end PeriodicBands
