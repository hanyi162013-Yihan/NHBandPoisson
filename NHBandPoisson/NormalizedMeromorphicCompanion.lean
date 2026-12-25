module

public import NHBandPoisson.MeromorphicCompanionCount
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.RCLike

/-! The normalized difference quotient in the companion estimate has a
removable singularity at the marked point. -/

@[expose] public section

open Complex Filter MeasureTheory Metric Real Set MeromorphicOn
open scoped Topology BigOperators

namespace NHBandPoisson

noncomputable def normalizedMeromorphicCompanion (f : ℂ → ℂ) (x : ℂ) (w : ℂ) : ℂ :=
  dslope f x w / deriv f x

theorem normalizedMeromorphicCompanion_self {f : ℂ → ℂ} {x : ℂ} (hd : deriv f x ≠ 0) :
    normalizedMeromorphicCompanion f x x = 1 := by
  rw [normalizedMeromorphicCompanion, dslope_same, div_self hd]

theorem normalizedMeromorphicCompanion_of_ne {f : ℂ → ℂ} {x w : ℂ} (hxw : w ≠ x) :
    normalizedMeromorphicCompanion f x w = (f w - f x) / ((w - x) * deriv f x) := by
  rw [normalizedMeromorphicCompanion, dslope_of_ne f hxw, slope_def_module, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem analyticAt_normalizedMeromorphicCompanion_self {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (normalizedMeromorphicCompanion f x) x := by
  have hAna : AnalyticAt ℂ (dslope f x) x := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with w hw hne
      exact (differentiableAt_dslope_of_ne hne).mpr hw.differentiableAt
    · exact continuousAt_dslope_same.mpr hf.differentiableAt
  unfold normalizedMeromorphicCompanion
  exact hAna.div_const

theorem meromorphic_normalizedMeromorphicCompanion {f : ℂ → ℂ} {x : ℂ}
    (hf : Meromorphic f) (hx : AnalyticAt ℂ f x) :
    Meromorphic (normalizedMeromorphicCompanion f x) := by
  intro w
  by_cases hw : w = x
  · subst w
    exact (analyticAt_normalizedMeromorphicCompanion_self hx).meromorphicAt
  · have hNear : ∀ᶠ z in 𝓝 w, z ≠ x := isOpen_ne.mem_nhds hw
    have hEq : normalizedMeromorphicCompanion f x =ᶠ[𝓝 w]
        fun z ↦ (f z - f x)/((z-x)*deriv f x) :=
      hNear.mono
        (fun _ hne ↦ normalizedMeromorphicCompanion_of_ne hne)
    have hNum : MeromorphicAt (fun z ↦ f z - f x) w :=
      (hf w).sub analyticAt_const.meromorphicAt
    have hDen : AnalyticAt ℂ (fun z ↦ (z-x)*deriv f x) w :=
      (analyticAt_id.sub analyticAt_const).mul analyticAt_const
    exact (hNum.div hDen.meromorphicAt).congr (hEq.symm.filter_mono nhdsWithin_le_nhds)

theorem analyticAt_normalizedMeromorphicCompanion_of_ne {f : ℂ → ℂ} {x w : ℂ}
    (hf : AnalyticAt ℂ f w) (hw : w ≠ x) (hd : deriv f x ≠ 0) :
    AnalyticAt ℂ (normalizedMeromorphicCompanion f x) w := by
  have hNear : ∀ᶠ z in 𝓝 w, z ≠ x := isOpen_ne.mem_nhds hw
  have hEq : normalizedMeromorphicCompanion f x =ᶠ[𝓝 w]
      fun z ↦ (f z-f x)/((z-x)*deriv f x) :=
    hNear.mono
      (fun _ hne ↦ normalizedMeromorphicCompanion_of_ne hne)
  exact ((hf.sub analyticAt_const).div
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)
    (mul_ne_zero (sub_ne_zero.mpr hw) hd)).congr hEq.symm

set_option maxHeartbeats 900000 in
/-- Jensen bounds the actual number of regular preimages in the inner disk.
The divisor of the normalized quotient supplies the pole term. -/
theorem regularPreimages_mul_log_two_le {f : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (hf : Meromorphic f) (hx : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) (hr : 0 < r) :
    let q := normalizedMeromorphicCompanion f x
    let D := MeromorphicOn.divisor q (closedBall x (4*r))
    let S := {w : ℂ | w ∈ closedBall x (2*r) ∧ w ≠ x ∧ AnalyticAt ℂ f w ∧ f w=f x}
    S.Finite ∧
      (S.ncard:ℝ) * Real.log 2 ≤ circleAverage (fun w ↦ Real.log ‖q w‖) x (4*r) +
        ∑ᶠ w, max 0 (-(D w:ℝ)) * Real.log ((4*r)*‖x-w‖⁻¹) := by
  classical
  intro q D S
  have hqA : AnalyticAt ℂ q x := analyticAt_normalizedMeromorphicCompanion_self hx
  have hq₁ : q x = 1 := normalizedMeromorphicCompanion_self hd
  have hq : Meromorphic q := meromorphic_normalizedMeromorphicCompanion hf hx
  have hqh : MeromorphicOn q (closedBall x (4*r)) := fun w _ ↦ hq w
  have hTopX : meromorphicOrderAt q x ≠ ⊤ := by
    have hq₀ : q x ≠ 0 := by simp [hq₁]
    rw [hqA.meromorphicOrderAt_eq, hqA.analyticOrderAt_eq_zero.mpr hq₀]
    simp
  have hTop (w : ℂ) : meromorphicOrderAt q w ≠ ⊤ :=
    hq.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x,hTopX⟩ w
  have hD (w : ℂ) (hw : w ∈ S) : 0 < D w := by
    have h4 : w ∈ closedBall x (4*r) := closedBall_subset_closedBall (by linarith) hw.1
    have hA : AnalyticAt ℂ q w :=
      analyticAt_normalizedMeromorphicCompanion_of_ne hw.2.2.1 hw.2.1 hd
    have hZ : q w = 0 := by
      change normalizedMeromorphicCompanion f x w = 0
      rw [normalizedMeromorphicCompanion_of_ne hw.2.1, hw.2.2.2, sub_self, zero_div]
    have hAT : analyticOrderAt q w ≠ ⊤ := by
      intro ht
      apply hTop w
      rw [hA.meromorphicOrderAt_eq,ht]
      rfl
    have hNat := (Nat.cast_analyticOrderNatAt hAT).symm
    have hNat₀ : analyticOrderNatAt q w ≠ 0 := by
      intro h0
      have he : analyticOrderAt q w = 0 := by rw [hNat,h0]; rfl
      exact (hA.analyticOrderAt_eq_zero.mp he) hZ
    change 0 < MeromorphicOn.divisor q (closedBall x (4*r)) w
    rw [MeromorphicOn.divisor_apply hqh h4, hA.meromorphicOrderAt_eq, hNat]
    change 0 < (↑((analyticOrderNatAt q w : ℕ) : ℤ) : WithTop ℤ).untop₀
    rw [WithTop.untop₀_coe]
    exact_mod_cast Nat.pos_of_ne_zero hNat₀
  have hS : S ⊆ D.support := fun w hw ↦ Function.mem_support.mpr (hD w hw).ne'
  have htFin : D.support.Finite := D.finiteSupport (isCompact_closedBall x (4*r))
  have hSF : S.Finite := htFin.subset hS
  refine ⟨hSF,?_⟩
  let t := htFin.toFinset
  let s := hSF.toFinset
  have ht : D.support = (↑t : Set ℂ) := htFin.coe_toFinset.symm
  have hs : s ⊆ t := fun w hw ↦ htFin.mem_toFinset.mpr (hS (hSF.mem_toFinset.mp hw))
  have hC : (S.ncard:ℝ) ≤
      ∑ w ∈ t, if w ∈ closedBall x (2*r) then max 0 (D w:ℝ) else 0 := by
    rw [Set.ncard_eq_toFinset_card S hSF]
    change (s.card:ℝ) ≤ _
    have hSum : (∑ w ∈ s, (1:ℝ)) = (s.card:ℝ) := by simp
    rw [← hSum]
    calc
      _ ≤ ∑ w ∈ s, if w ∈ closedBall x (2*r) then max 0 (D w:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro w hw
        have hwS := hSF.mem_toFinset.mp hw
        rw [if_pos hwS.1]
        exact le_max_of_le_right (by exact_mod_cast (hD w hwS))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun w _ _ ↦ by positivity)
  have hJ := meromorphic_innerZeros_mul_log_two_le hr hqh hqA hq₁ t ht
  have hSupp :
      Function.support (fun w : ℂ ↦ max 0 (-(D w:ℝ))*Real.log ((4*r)*‖x-w‖⁻¹)) ⊆ ↑t := by
    intro w hw
    rw [← ht]
    apply Function.mem_support.mpr
    intro hw₀
    exact (Function.mem_support.mp hw) (by simp [hw₀])
  rw [finsum_eq_sum_of_support_subset _ hSupp]
  exact (mul_le_mul_of_nonneg_right hC (Real.log_nonneg (by norm_num))).trans hJ

end NHBandPoisson
