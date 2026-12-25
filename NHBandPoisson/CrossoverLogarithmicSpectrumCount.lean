module

public import NHBandPoisson.CrossoverDeterminantRootCount
public import NHBandPoisson.SpectralRotation
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The logarithmic count in Jensen's inequality is a measurable
test of the complementary spectrum. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace NHBandPoisson

def logarithmicDiskWeight (R : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖≤R then Real.log (R*‖z‖⁻¹) else 0

theorem measurable_logarithmicDiskWeight (R : ℝ) :
    Measurable (logarithmicDiskWeight R) :=
  ((measurable_const.mul measurable_norm.inv).log).ite
    (measurableSet_le measurable_norm measurable_const) measurable_const

theorem logarithmicDiskWeight_nonneg (R : ℝ) (z : ℂ) :
    0≤logarithmicDiskWeight R z := by
  unfold logarithmicDiskWeight
  split_ifs with h
  · by_cases hz : z=0
    · simp [hz]
    · rw [← div_eq_mul_inv]
      exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hz)).mpr h)
  · exact le_rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverLogarithmicSpectrumCount (R : ℝ) (B : Matrix I I ℂ) : ℝ :=
  2*∑ i,logarithmicDiskWeight R (orderedEigenvalues B i)

theorem measurable_crossoverLogarithmicSpectrumCount (R : ℝ) :
    Measurable (crossoverLogarithmicSpectrumCount (I:=I) R) := by
  unfold crossoverLogarithmicSpectrumCount
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_logarithmicDiskWeight R).comp ((measurable_pi_apply i).comp measurable_orderedEigenvalues)

theorem crossoverLogarithmicSpectrumCount_nonneg (R : ℝ) (B : Matrix I I ℂ) :
    0≤crossoverLogarithmicSpectrumCount R B :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ logarithmicDiskWeight_nonneg _ _)

private theorem crossoverLogarithmicSpectrumCount_eq_roots (R : ℝ) (B : Matrix I I ℂ) :
    crossoverLogarithmicSpectrumCount R B =
      2*(∑ u ∈ B.charpoly.roots.toFinset.filter (fun z ↦ ‖z‖≤R),
        (B.charpoly.rootMultiplicity u:ℝ)*Real.log (R*‖u‖⁻¹)) := by
  classical
  unfold crossoverLogarithmicSpectrumCount
  congr 1
  rw [sum_orderedEigenvalues_eq_sum_roots,Finset.sum_multiset_map_count,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Polynomial.count_roots,nsmul_eq_mul,logarithmicDiskWeight]
  split <;> simp

/-- Shift and scale can be applied directly to the labelled eigenvalues
in a sum, with multiplicities preserved. -/
theorem sum_crossoverOrderedEigenvalues_shift_scale {V : Type*} [AddCommMonoid V]
    (B : Matrix I I ℂ) (a : ℂ) {ε : ℂ} (hε : ε≠0) (g : ℂ→V) :
    (∑ j,g (orderedEigenvalues (ε⁻¹ • (B-a • 1)) j)) =
      ∑ j,g (ε⁻¹*(orderedEigenvalues B j-a)) := by
  rw [sum_orderedEigenvalues_eq_sum_roots,roots_charpoly_smul_of_ne_zero _ (inv_ne_zero hε)]
  rw [sub_eq_add_neg,← neg_smul,roots_charpoly_add_scalar]
  rw [sum_orderedEigenvalues_eq_sum_roots B (fun z ↦ g (ε⁻¹*(z-a))),
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,sub_eq_add_neg,mul_comm _ ε⁻¹]

theorem crossoverLogarithmicSpectrumCount_shift_scale (R : ℝ) (B : Matrix I I ℂ)
    (a : ℂ) {ε : ℂ} (hε : ε≠0) :
    crossoverLogarithmicSpectrumCount R (ε⁻¹ • (B-a • 1)) =
      2*∑ j, logarithmicDiskWeight R (ε⁻¹*(orderedEigenvalues B j-a)) := by
  unfold crossoverLogarithmicSpectrumCount
  rw [sum_crossoverOrderedEigenvalues_shift_scale B a hε]

theorem crossoverLogarithmicSpectrumCount_le_log_circleAverage (B : Matrix I I ℂ) {a ε : ℂ}
    (c : ℂ) (hε : ε≠0) (hB : (B-a • 1).det≠0) {R : ℝ} (hR : 0<R) :
    crossoverLogarithmicSpectrumCount R (ε⁻¹ • (B-a • 1)) ≤
      Real.log (Real.circleAverage
        (fun z ↦ ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det/(B-a • 1).det‖^2) 0 R) := by
  rw [crossoverLogarithmicSpectrumCount_eq_roots]
  exact crossover_logarithmic_schurComplementRootCount_le B c hε hB hR

theorem exp_crossoverLogarithmicSpectrumCount_le_circleAverage (B : Matrix I I ℂ) {a ε : ℂ}
    (c : ℂ) (hε : ε≠0) (hB : (B-a • 1).det≠0) {R : ℝ} (hR : 0<R) :
    Real.exp (crossoverLogarithmicSpectrumCount R (ε⁻¹ • (B-a • 1))) ≤
      Real.circleAverage (fun z ↦ ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det/(B-a • 1).det‖^2) 0 R := by
  rw [crossoverLogarithmicSpectrumCount_eq_roots]
  exact crossover_exp_logarithmic_schurComplementRootCount_le B c hε hB hR

end NHBandPoisson
