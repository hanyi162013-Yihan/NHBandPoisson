module

public import NHBandPoisson.CrossoverArcCutMarkIntegral
public import NHBandPoisson.CrossoverArcBipartiteTransfer

/-! The interval source has only endpoint jumps and preserves local
integrability of each continuous bridge field. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem intervalIntegrable_crossoverArcIntervalMark_mul (d : ℝ) (a : ℝ→ℂ) (ha : Continuous a)
    (t : ℝ) : IntervalIntegrable (fun x ↦ crossoverArcIntervalMark d x*a x) volume 0 t := by
  have h (x : ℝ) : crossoverArcIntervalMark d x*a x=(Icc 0 d).indicator a x := by
    by_cases hx : x∈Icc (0:ℝ) d
    · rw [crossoverArcIntervalMark,indicator_of_mem hx,indicator_of_mem hx,one_mul]
    · rw [crossoverArcIntervalMark,indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  simp_rw [h]
  exact ⟨(ha.intervalIntegrable 0 t).1.indicator measurableSet_Icc,
    (ha.intervalIntegrable 0 t).2.indicator measurableSet_Icc⟩

theorem continuousAt_crossoverArcIntervalMark_of_pos {d t : ℝ} (ht : 0<t) (hd : t≠d) :
    ContinuousAt (crossoverArcIntervalMark d) t := by
  rcases lt_or_gt_of_ne hd with h | h
  · refine continuousAt_const (y:=(1:ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht h] with x hx
    exact indicator_of_mem (mem_Icc_of_Ioo hx) _
  · refine continuousAt_const (y:=(0:ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact indicator_of_notMem (fun h' : x∈Icc (0:ℝ) d ↦ hx.not_ge h'.2) _

theorem exists_norm_bound_crossoverArcBipartiteCoefficient (r s : ℂ) (p q : ℝ→ℂ)
    {B : ℝ} (hp : ∀ t∈Icc (0:ℝ) 1,‖p t‖≤B) (hq : ∀ t∈Icc (0:ℝ) 1,‖q t‖≤B) :
    ∃ R : ℝ, ∀ t∈Icc (0:ℝ) 1, ‖crossoverArcBipartiteCoefficient r s p q t‖≤R := by
  let K := Metric.closedBall (0:ℂ) (‖r‖*B) ×ˢ Metric.closedBall (0:ℂ) (‖s‖*B)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_crossoverArcBipartiteCoupling_pair.continuousOn
  refine ⟨R,fun t ht ↦ hR (r*q t,s*p t) ⟨?_,?_⟩⟩
  · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right,norm_mul]; gcongr; exact hq t ht)
  · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right,norm_mul]; gcongr; exact hp t ht)

end NHBandPoisson
