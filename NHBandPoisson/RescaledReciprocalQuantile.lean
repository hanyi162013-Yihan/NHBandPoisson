module

public import NHBandPoisson.RealProbabilityQuantileLowerTail
public import NHBandPoisson.ReciprocalMinimumGumbel

/-! Under an exponential lower-tail prefactor, the reciprocal
quantile has the same extreme scale as a rate-one exponential. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def rescaledReciprocalQuantile (μ : Measure ℝ) (β C : ℝ) (W : ℕ) (y : ℝ) : ℝ :=
  β/realProbabilityQuantile μ (Real.exp (-(y+Real.log W)))-Real.log (C*(W:ℝ))

theorem measurable_rescaledReciprocalQuantile (μ : Measure ℝ) (β C : ℝ) (W : ℕ) :
    Measurable (rescaledReciprocalQuantile μ β C W) := by
  unfold rescaledReciprocalQuantile
  exact (measurable_const.div ((measurable_realProbabilityQuantile μ).comp
    ((continuous_id.add continuous_const).neg.rexp.measurable))).sub measurable_const

theorem monotoneOn_rescaledReciprocalQuantile {μ : Measure ℝ} {β C : ℝ}
    (hβ : 0 ≤ β) (hZero : cdf μ 0 = 0) (W : ℕ) :
    MonotoneOn (rescaledReciprocalQuantile μ β C W) (Ioi (-Real.log W)) := by
  intro y hy z hz hyz
  let u (w : ℝ) := Real.exp (-(w+Real.log W))
  let Q := realProbabilityQuantile μ
  have hu (w : ℝ) (hw : w ∈ Ioi (-Real.log W)) : u w ∈ Ioo (0:ℝ) 1 := by
    refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩
    change -Real.log W < w at hw
    linarith
  have hU : u z ≤ u y := Real.exp_le_exp.mpr (by linarith)
  have hQ : Q (u z) ≤ Q (u y) :=
    (realProbabilityQuantile_le_iff μ (hu z hz)).mpr
      (hU.trans ((realProbabilityQuantile_le_iff μ (hu y hy)).mp le_rfl))
  have hPos (w : ℝ) (hw : w ∈ Ioi (-Real.log W)) : 0 < Q (u w) := by
    apply (realProbabilityQuantile_gt_iff μ (hu w hw)).mpr
    rw [hZero]
    exact (hu w hw).1
  exact sub_le_sub_right (div_le_div_of_nonneg_left hβ (hPos z hz) hQ) _

theorem rescaledReciprocalQuantile_eq_of_le_neg_log {μ : Measure ℝ} (β C : ℝ) (W : ℕ)
    {y : ℝ} (hy : y ≤ -Real.log W) :
    rescaledReciprocalQuantile μ β C W y = -Real.log (C*(W:ℝ)) := by
  have hE : 1 ≤ Real.exp (-(y+Real.log W)) := Real.one_le_exp_iff.mpr (by linarith)
  have he : Real.exp (-(y+Real.log W)) ∉ Ioo (0:ℝ) 1 := fun h ↦ h.2.not_ge hE
  unfold rescaledReciprocalQuantile realProbabilityQuantile
  rw [ite_eq_right he,div_zero,zero_sub]

theorem tendsto_rescaledReciprocalQuantile {μ : Measure ℝ} {β C : ℝ} (hC : 0 < C)
    (hInv : Tendsto (fun u : ℝ ↦ β/realProbabilityQuantile μ u+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.log C))) (y : ℝ) :
    Tendsto (fun W : ℕ ↦ rescaledReciprocalQuantile μ β C W y) atTop (𝓝 y) := by
  let u (W : ℕ) := Real.exp (-(y+Real.log W))
  have hS : Tendsto (fun W : ℕ ↦ y+Real.log W) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto u atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hS))
      (Eventually.of_forall fun _ ↦ Real.exp_pos _)
  have h := ((hInv.comp hu).sub_const (Real.log C)).const_add y
  rw [sub_self,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with W hW
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  change y+(β/realProbabilityQuantile μ (u W)+Real.log (u W)-Real.log C) =
    β/realProbabilityQuantile μ (u W)-Real.log (C*(W:ℝ))
  rw [Real.log_mul hC.ne' hW'.ne']
  unfold u
  rw [Real.log_exp]
  ring


theorem eventually_rescaledReciprocalQuantile_preimage_subset_Icc {μ : Measure ℝ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 < C) (hZero : cdf μ 0 = 0)
    (hInv : Tendsto (fun u : ℝ ↦ β/realProbabilityQuantile μ u+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.log C))) (a b : ℝ) :
    ∀ᶠ W : ℕ in atTop, -Real.log W < a-1 ∧
      (rescaledReciprocalQuantile μ β C W) ⁻¹' Icc a b ⊆ Icc (a-1) (b+1) := by
  let g := rescaledReciprocalQuantile μ β C
  have hAt : Tendsto (fun W : ℕ ↦ Real.log W) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCl : ∀ᶠ W : ℕ in atTop, g W (a-1) < a :=
    (tendsto_rescaledReciprocalQuantile hC hInv (a-1)).eventually (Iio_mem_nhds (by linarith))
  have hCr : ∀ᶠ W : ℕ in atTop, b < g W (b+1) :=
    (tendsto_rescaledReciprocalQuantile hC hInv (b+1)).eventually (Ioi_mem_nhds (by linarith))
  have hOff := (tendsto_reciprocalMinimumLogScale_atTop hC 0).eventually_gt_atTop (-a)
  filter_upwards [hAt.eventually_gt_atTop (-(a-1)),hAt.eventually_gt_atTop (-(b+1)),hCl,hCr,hOff]
    with W hA hB hL hU hOff
  have hLA : -Real.log W < a-1 := by linarith
  have hLB : -Real.log W < b+1 := by linarith
  have hMono := monotoneOn_rescaledReciprocalQuantile (C:=C) hβ hZero W
  refine ⟨hLA,?_⟩
  intro y hy
  change g W y ∈ Icc a b at hy
  constructor
  · by_contra! hl
    by_cases hy' : -Real.log W < y
    · exact hy.1.not_gt ((hMono hy' hLA hl.le).trans_lt hL)
    · have he : g W y = -Real.log (C*(W:ℝ)) :=
        rescaledReciprocalQuantile_eq_of_le_neg_log β C W (le_of_not_gt hy')
      rw [he] at hy
      linarith [hy.1]
  · by_contra! hr
    exact (not_lt_of_ge (show g W y ≤ b from hy.2)) (hU.trans_le (hMono hLB (hLB.trans hr) hr.le))

end NHBandPoisson
