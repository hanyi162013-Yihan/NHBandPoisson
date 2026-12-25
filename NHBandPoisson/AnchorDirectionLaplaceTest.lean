module

public import NHBandPoisson.PeriodicAnchorDirectionPointProcess
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Averaging the exponential of a direction-marked test over an
independent mark law produces a compactly supported test of the base. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def anchorDirectionMarkLaplaceAverage (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : ℂ × ℝ) : ℝ :=
  ∫ y, Real.exp (-f.val ((p, circleZeroProfileMark), y)) ∂(Q : Measure Y)

theorem continuous_anchorDirectionMarkLaplaceAverage (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) :
    Continuous (anchorDirectionMarkLaplaceAverage Q f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hCont (q : ℂ × ℝ) :
      Continuous (fun y ↦ Real.exp (-f.val ((q, circleZeroProfileMark), y))) :=
    ((f.val.continuous.comp (continuous_const.prodMk continuous_id)).neg).rexp
  have hBound : ∀ q : ℂ × ℝ, ∀ y : Y, ‖Real.exp (-f.val ((q, circleZeroProfileMark), y))‖ ≤ 1 := by
    intro q y
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property _))
  have hT (y : Y) : ContinuousAt (fun q : ℂ × ℝ ↦ Real.exp (-f.val ((q, circleZeroProfileMark), y))) p :=
    ((f.val.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)).neg.rexp).continuousAt
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun q ↦ (hCont q).aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ae_of_all _ (hBound q)) (integrable_const _) (ae_of_all _ hT)

theorem anchorDirectionMarkLaplaceAverage_pos_le_one (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : ℂ × ℝ) :
    0 < anchorDirectionMarkLaplaceAverage Q f p ∧ anchorDirectionMarkLaplaceAverage Q f p ≤ 1 := by
  obtain ⟨C, hC⟩ := f.val.hasCompactSupport.exists_bound_of_continuous f.val.continuous
  let u (y : Y) := Real.exp (-f.val ((p, circleZeroProfileMark), y))
  have hM : Measurable u :=
    ((f.val.continuous.comp (continuous_const.prodMk continuous_id)).neg.rexp).measurable
  have hU (y : Y) : u y ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property _))
  have hL (y : Y) : Real.exp (-C) ≤ u y :=
    Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self (f.val ((p, circleZeroProfileMark), y))).trans
      (by simpa only [Real.norm_eq_abs] using hC ((p, circleZeroProfileMark), y))))
  have hI : Integrable u (Q : Measure Y) := by
    apply Integrable.of_bound hM.aestronglyMeasurable 1
    exact ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hU y
  have hLo := integral_mono (integrable_const (Real.exp (-C))) hI hL
  have hHi := integral_mono hI (integrable_const (1 : ℝ)) hU
  change 0 < (∫ y, u y ∂(Q : Measure Y)) ∧ (∫ y, u y ∂(Q : Measure Y)) ≤ 1
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hLo hHi
  exact ⟨(Real.exp_pos _).trans_le hLo, hHi⟩

def anchorDirectionEffectiveEnergy (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : ℂ × ℝ) : ℝ :=
  -Real.log (anchorDirectionMarkLaplaceAverage Q f p)

theorem continuous_anchorDirectionEffectiveEnergy (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) :
    Continuous (anchorDirectionEffectiveEnergy Q f) :=
  ((continuous_anchorDirectionMarkLaplaceAverage Q f).log
    (fun p ↦ (anchorDirectionMarkLaplaceAverage_pos_le_one Q f p).1.ne')).neg

theorem anchorDirectionEffectiveEnergy_nonneg (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : ℂ × ℝ) :
    0 ≤ anchorDirectionEffectiveEnergy Q f p := by
  obtain ⟨hPos, hLe⟩ := anchorDirectionMarkLaplaceAverage_pos_le_one Q f p
  exact neg_nonneg.mpr (Real.log_nonpos hPos.le hLe)

theorem exp_neg_anchorDirectionEffectiveEnergy (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : ℂ × ℝ) :
    Real.exp (-anchorDirectionEffectiveEnergy Q f p) = anchorDirectionMarkLaplaceAverage Q f p := by
  rw [anchorDirectionEffectiveEnergy, neg_neg, Real.exp_log (anchorDirectionMarkLaplaceAverage_pos_le_one Q f p).1]

theorem anchorDirectionEffectiveEnergy_eq_zero (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : ℂ × ℝ)
    (hZero : ∀ y, f.val ((p, circleZeroProfileMark), y) = 0) :
    anchorDirectionEffectiveEnergy Q f p = 0 := by
  simp [anchorDirectionEffectiveEnergy, anchorDirectionMarkLaplaceAverage, hZero]

def anchorDirectionBaseTest (left : Bool) (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) :
    CompactLaplaceTest OrientedBarycenterPoint := by
  let H (p : OrientedBarycenterPoint) :=
    if p.1 = left then anchorDirectionEffectiveEnergy Q f p.2 else 0
  have hH : Continuous H := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    by_cases h : b = left
    · simpa only [H, h, ite_true] using continuous_anchorDirectionEffectiveEnergy Q f
    · simpa only [H, h, ite_false] using (continuous_const : Continuous (fun _ : ℂ × ℝ ↦ (0 : ℝ)))
  let π (p : AnchorDirectionPoint Y) := p.1.1
  have hπ : Continuous π := continuous_fst.comp continuous_fst
  let K := (univ : Set Bool) ×ˢ (π '' tsupport (f.val : AnchorDirectionPoint Y → ℝ))
  have hK : IsCompact K := isCompact_univ.prod (f.val.hasCompactSupport.image hπ)
  have hSupp : support H ⊆ K := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    by_contra hn
    have hZero (y : Y) : f.val ((p.2, circleZeroProfileMark), y) = 0 := by
      by_contra hy
      exact hn ⟨((p.2, circleZeroProfileMark), y), subset_tsupport _ hy, rfl⟩
    exact hp (by simp [H, anchorDirectionEffectiveEnergy_eq_zero Q f p.2 hZero])
  have hCompact : HasCompactSupport H :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hSupp hK.isClosed)
  exact ⟨⟨⟨H, hH⟩, hCompact⟩, fun p ↦ by
    change 0 ≤ H p
    by_cases h : p.1 = left
    · simp [H, h, anchorDirectionEffectiveEnergy_nonneg]
    · simp [H, h]⟩

theorem anchorDirectionBaseTest_apply (left : Bool) (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : OrientedBarycenterPoint) :
    (anchorDirectionBaseTest left Q f).val p =
      if p.1 = left then anchorDirectionEffectiveEnergy Q f p.2 else 0 := rfl

theorem markedSpatialLaplaceIntensity_anchorDirectionBaseTest (left : Bool) (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (w : ℂ) :
    markedSpatialLaplaceIntensity (anchorDirectionBaseTest left Q f) w =
      ∫ t, (1 - anchorDirectionMarkLaplaceAverage Q f (w, t)) ∂uniformBlockLocationLaw := by
  unfold markedSpatialLaplaceIntensity
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    change 1 - Real.exp (-((anchorDirectionBaseTest left Q f).val (false, (w, t)) +
      (anchorDirectionBaseTest left Q f).val (true, (w, t)))) = _
    cases left <;> simp [anchorDirectionBaseTest_apply, exp_neg_anchorDirectionEffectiveEnergy]

end NHBandPoisson
