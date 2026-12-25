module

public import PeriodicBands.MatrixQuantileBoundMonotonicity
public import PeriodicBands.MatrixSingularContinuity

/-! # The finite-block quantile invariant is a Borel event -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem matrixQuantileBound_measurableSet {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Ω → Matrix ι κ ℂ) (hA : Measurable A) (H : Ω → ℝ) (hH : Measurable H)
    (M q₀ d : ℕ) (K : ℝ) :
    MeasurableSet {ω | MatrixQuantileBound M q₀ K (H ω) d (A ω)} := by
  have hEq : {ω | MatrixQuantileBound M q₀ K (H ω) d (A ω)} =
      ⋂ q : ℕ, {ω | q₀ ≤ q → q ≤ M →
        matrixSingularValues (A ω) q ≤ K * H ω ^ d * ((M : ℝ) / q) ^ d} := by
    ext ω
    simp only [MatrixQuantileBound, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hEq]
  apply MeasurableSet.iInter
  intro q
  by_cases hq₀ : q₀ ≤ q
  · by_cases hqM : q ≤ M
    · have hBound : Measurable (fun ω => K * H ω ^ d * ((M : ℝ) / q) ^ d) := by fun_prop
      have hBody := measurableSet_le ((matrix_singular_measurable q).comp hA) hBound
      simpa only [hq₀, hqM, forall_const, Function.comp_def] using hBody
    · simp only [hqM, IsEmpty.forall_iff, implies_true, Set.ofPred_true, MeasurableSet.univ]
  · simp only [hq₀, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

end PeriodicBands
