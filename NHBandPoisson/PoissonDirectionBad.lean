module

public import NHBandPoisson.PoissonShiftBetaTail
public import NHBandPoisson.PoissonRatioIncrements
public import NHBandPoisson.PathScoreRegularity

/-! Section C.1 for a deleted row of an ordinary path. If the missing
share is small, the score of the physical profile differs from the score
of the conditional Gibbs potential by at most six times that share. The
physical margin is then positive also at the two endpoints. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def directionBad (n : ℕ) (q c : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ j, openPathVertexMargin (fun _ ↦ q) y j < c}

theorem measurableSet_directionBad (n : ℕ) (q c : ℝ) : MeasurableSet (directionBad n q c) := by
  rw [show directionBad n q c = ⋃ j : Fin (n+1),
    {y : Fin n → ℝ | openPathVertexMargin (fun _ ↦ q) y j < c} by ext; simp [directionBad]]
  refine MeasurableSet.iUnion fun j ↦ measurableSet_lt ?_ measurable_const
  unfold openPathVertexMargin openPathVertexRatio openPathVertexLeft openPathVertexRight
  refine measurable_const.sub (measurable_const.div
    ((measurable_const.add (Finset.measurable_fun_sum _ fun i _ ↦ ?_)).add
      (Finset.measurable_fun_sum _ fun i _ ↦ ?_)))
  · by_cases h : i.succ = j <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · by_cases h : i.castSucc = j <;> simp only [h,ite_true,ite_false] <;> fun_prop

def DirectionScoreMargin (n : ℕ) (q ε c : ℝ) : Prop :=
  ∀ y : Fin n → ℝ, (∀ j, |openPathEdgeScore (fun _ ↦ q) y j| ≤ ε) →
    ∀ j, c ≤ openPathVertexMargin (fun _ ↦ q) y j

theorem direction_bad_branch (hW : 2 ≤ W) (r : Fin (n+1)) (b : Bool)
    {δ q u U L c ε : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*(W:ℝ)) (hu : u ∈ Icc 0 1) (hum : u ≤ U) (hL : 0 ≤ L)
    (hg : 20/(W:ℝ)+Real.sqrt (44*L/W)+6*U ≤ ε) (hmargin : DirectionScoreMargin n q ε c) :
    let ν := growingDensityPinnedBranchTiltedMeasure W r b q u
    ν (directionBad n q c) ≤ (n * ENNReal.ofReal (2*Real.exp (-L))) * ν univ := by
  intro ν
  let H (y : Fin n → ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r b q y)
  let Q := growingDensityPinEnergyCoefficient r q u
  have hQ (i : Fin (n+1)) := growingDensityPinEnergyCoefficient_mem_Icc r i hq hu
  have hm : Measurable H :=
    (continuous_log_growingDensityPinnedBranchPrefactor hW r b hq.1 hδ hq.2 hWide).measurable
  have hLip : ∀ i y t, H y - H (openPathCoordinateShift y i t) ≤ 20*|t| :=
    fun i y t ↦ log_growingDensityPinnedBranchPrefactor_coordinate_sub_le hW r b
      hq.1 hδ hq.2 hWide y i t
  have hwp : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have sub : directionBad n q c ⊆
      {y | ∃ j, 20/(W:ℝ)+Real.sqrt (44*L/W) < |openPathEdgeScore Q y j|} := by
    rintro y ⟨i,hi⟩
    by_contra hbad
    apply (not_lt_of_ge (hmargin y ?_ i)) hi
    intro j
    have hj : |openPathEdgeScore Q y j| ≤ 20/(W:ℝ)+Real.sqrt (44*L/W) :=
      le_of_not_gt (fun h ↦ hbad ⟨j,h⟩)
    have ht := growingDensityPin_abs_edgeScore_sub_le r hq.1 hu.1 y j
    have ht' : 6*q*u ≤ 6*U := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hu.1 (hq.2.trans (by linarith))).trans hum) (by norm_num)
    exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (openPathEdgeScore Q y j))).trans
      ((add_le_add (ht.trans ht') hj).trans (by rw [add_comm]; exact hg))
  have hEq : ν = _ := growingDensityPin_withDensity_exp_eq r q u (W:ℝ) volume hm
  rw [hEq,Measure.smul_apply,Measure.smul_apply,withDensity_apply _ (measurableSet_directionBad _ _ _),
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp only [smul_eq_mul]
  have h := (lintegral_mono_set sub).trans (openPathGibbs_anyTail_le
    (fun i ↦ (hQ i).1) (fun i ↦ (hQ i).2.trans (by linarith)) hwp volume hm hLip hL)
  exact (mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp ((W:ℝ)*u*q)))) h).trans_eq (by ac_rfl)

end NHBandPoisson

