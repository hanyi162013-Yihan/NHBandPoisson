module

public import NHBandPoisson.DyadicPathReflection
public import NHBandPoisson.PoissonSwitchBrownianGridCrossing

/-! Gaussian increments give reflection invariance at every fixed dyadic
time and at the first crossing observed on a dyadic grid. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 6000000 in
private theorem map_reflectPath_eval_refiningGrid {m k : ℕ} (h : m ≤ k) (j : Fin (2^m+1)) :
    (((poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map
      (unitIntervalReflectPath (unitDyadicGrid m j))).map (unitDyadicPathEval k)) =
      (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map (unitDyadicPathEval k) := by
  let n := 2^k
  let t := unitDyadicGrid k
  let d := unitDyadicInclusion h j
  let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let ν (i : Fin n) :=
    gaussianReal 0 ((((t i.succ:ℝ)-(t i.castSucc:ℝ))*poissonSwitchVarianceRate).toNNReal)
  have (i : Fin n) : IsProbabilityMeasure (ν i) := by unfold ν; infer_instance
  let P := Measure.pi ν
  let e := unitDyadicPathEval k
  let s := switchIncrementPrefixSum (k:=n)
  let R := unitIntervalReflectPath (t d)
  let U (y : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
    if i ≤ d then y i else 2*y d-y i
  let V := reflectSwitchWalkAfter d
  have hE : Measurable e := (continuous_unitDyadicPathEval k).measurable
  have hS : Measurable s := (continuous_switchIncrementPrefixSum n).measurable
  have hR : Measurable R := (continuous_unitIntervalReflectPath _).measurable
  have hU : Measurable U := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ≤ d
    · simp only [U,hi,ite_true]
      exact measurable_pi_apply i
    · simp only [U,hi,ite_false]
      exact (measurable_const.mul (measurable_pi_apply d)).sub (measurable_pi_apply i)
  have hV : Measurable V := measurable_reflectSwitchWalkAfter d
  have hER : e ∘ R = U ∘ e := by
    funext f i
    change unitIntervalReflectPath (t d) f (t i) = _
    by_cases hi : i ≤ d
    · rw [unitIntervalReflectPath_apply_of_le (monotone_unitDyadicGrid k hi)]
      simp [U,e,unitDyadicPathEval,hi]
    · rw [unitIntervalReflectPath_apply_of_ge (monotone_unitDyadicGrid k (le_of_not_ge hi))]
      simp [U,e,unitDyadicPathEval,hi]
  have hUS : U ∘ s = s ∘ V := by
    funext x i
    by_cases hi : i ≤ d
    · exact (ite_eq_left hi).trans (switchIncrementPrefixSum_reflect_before x hi).symm
    · exact (ite_eq_right hi).trans (switchIncrementPrefixSum_reflect_after x (le_of_not_ge hi)).symm
  have hSym : P.map V = P := map_pi_reflectSwitchWalkAfter ν
    (fun i ↦ by unfold ν; rw [gaussianReal_map_neg,neg_zero]) d
  have hMap : Q.map e = P.map s := map_poissonSwitchBrownianPathLaw_unitDyadicGrid k
  rw [← unitDyadicGrid_inclusion h j]
  change (Q.map R).map e = Q.map e
  calc
    _ = (Q.map e).map U := by rw [Measure.map_map hE hR,Measure.map_map hU hE,hER]
    _ = (P.map V).map s := by rw [hMap,Measure.map_map hU hS,Measure.map_map hS hV,hUS]
    _ = _ := by rw [hSym,hMap]

set_option maxHeartbeats 6000000 in
theorem poissonSwitchBrownianPathLaw_map_reflectPath_dyadic (m : ℕ) (j : Fin (2^m+1)) :
    poissonSwitchBrownianPathLaw.map (unitIntervalReflectPath (unitDyadicGrid m j)) =
      poissonSwitchBrownianPathLaw := by
  let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let R := unitIntervalReflectPath (unitDyadicGrid m j)
  have hR : Measurable R := (continuous_unitIntervalReflectPath _).measurable
  apply probabilityMeasure_eq_of_unitDyadicPathEval
  intro l
  apply ProbabilityMeasure.toMeasure_injective
  let k := max m l
  let G (y : Fin (2^k+1) → ℝ) (i : Fin (2^l+1)) := y (unitDyadicInclusion (le_max_right m l) i)
  have hG : Measurable G := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hE : Measurable (unitDyadicPathEval k) := (continuous_unitDyadicPathEval k).measurable
  have he : G ∘ unitDyadicPathEval k = unitDyadicPathEval l := by
    funext f i
    change f (unitDyadicGrid k (unitDyadicInclusion (le_max_right m l) i)) = f (unitDyadicGrid l i)
    rw [unitDyadicGrid_inclusion]
  have hm := congrArg (fun μ : Measure (Fin (2^k+1) → ℝ) ↦ μ.map G)
    (map_reflectPath_eval_refiningGrid (le_max_left m l) j)
  change (Q.map R).map (unitDyadicPathEval l) = Q.map (unitDyadicPathEval l)
  change ((Q.map R).map (unitDyadicPathEval k)).map G = (Q.map (unitDyadicPathEval k)).map G at hm
  rw [Measure.map_map hG hE,Measure.map_map hG hE,he] at hm
  exact hm

theorem measurePreserving_poissonSwitchBrownianPathLaw_unitDyadicReflectPath (m : ℕ) (a : ℝ) :
    MeasurePreserving (unitDyadicReflectPath m a) (poissonSwitchBrownianPathLaw : Measure _)
      (poissonSwitchBrownianPathLaw : Measure _) := by
  let J := firstAboveIndex a ∘ unitDyadicPathEval m
  let F (i : Fin (2^m+1)) := unitIntervalReflectPath (unitDyadicGrid m i)
  have hJ : Measurable J := (measurable_firstAboveIndex _ a).comp
    (continuous_unitDyadicPathEval m).measurable
  have hF (i) : MeasurePreserving (F i) (poissonSwitchBrownianPathLaw : Measure _)
      (poissonSwitchBrownianPathLaw : Measure _) :=
    ⟨(continuous_unitIntervalReflectPath _).measurable,
      congrArg (fun μ : ProbabilityMeasure C(unitInterval, ℝ) ↦ μ.toMeasure)
        (poissonSwitchBrownianPathLaw_map_reflectPath_dyadic m i)⟩
  refine measurePreserving_countable_selector (J:=J) (F:=F) hJ hF fun i f ↦ ?_
  apply firstAboveIndex_congr_of_agree
  intro l hl
  exact unitIntervalReflectPath_apply_of_le (monotone_unitDyadicGrid m hl) f

end NHBandPoisson.PlanarPoissonSample
