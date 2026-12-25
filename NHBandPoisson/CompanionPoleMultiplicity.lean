module

public import NHBandPoisson.NormalizedMeromorphicCompanion

/-! A regular base point creates no new poles in the normalized
companion quotient. -/

@[expose] public section

open Filter Metric Set MeromorphicOn
open scoped Topology BigOperators

namespace NHBandPoisson

theorem meromorphicOrderAt_normalizedCompanion_ge
    {f : ℂ → ℂ} {x w : ℂ} {d : ℤ} (hM : Meromorphic f)
    (hx : AnalyticAt ℂ f x) (hd : deriv f x≠0) (hd' : d≤0)
    (hf : (d:WithTop ℤ)≤meromorphicOrderAt f w) :
    (d:WithTop ℤ)≤meromorphicOrderAt (normalizedMeromorphicCompanion f x) w := by
  by_cases hw : w=x
  · subst w
    exact (by exact_mod_cast hd' : (d:WithTop ℤ)≤0).trans
      (analyticAt_normalizedMeromorphicCompanion_self hx).meromorphicOrderAt_nonneg
  · have hE : normalizedMeromorphicCompanion f x =ᶠ[𝓝[≠] w]
        fun z ↦ (f z-f x)/((z-x)*deriv f x) := by
      have hn : ∀ᶠ z in 𝓝 w, z≠x := isOpen_ne.mem_nhds hw
      exact (hn.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ normalizedMeromorphicCompanion_of_ne hz
    have hDen : AnalyticAt ℂ (fun z ↦ (z-x)*deriv f x) w :=
      (analyticAt_id.sub analyticAt_const).mul analyticAt_const
    have hDen₀ : (w-x)*deriv f x≠0 := mul_ne_zero (sub_ne_zero.mpr hw) hd
    have hDenOrder : meromorphicOrderAt (fun z ↦ (z-x)*deriv f x) w=0 := by
      rw [hDen.meromorphicOrderAt_eq,hDen.analyticOrderAt_eq_zero.mpr hDen₀]
      rfl
    have hConst : AnalyticAt ℂ (fun _ : ℂ ↦ -(f x)) w := analyticAt_const
    have hNum : (fun z ↦ f z-f x) = f + (fun _ : ℂ ↦ -(f x)) := by
      funext z
      exact sub_eq_add_neg _ _
    rw [meromorphicOrderAt_congr hE]
    change (d:WithTop ℤ)≤meromorphicOrderAt ((fun z ↦ f z-f x)/(fun z ↦ (z-x)*deriv f x)) w
    have hNumM : MeromorphicAt (fun z ↦ f z-f x) w := (hM w).sub analyticAt_const.meromorphicAt
    rw [meromorphicOrderAt_div hNumM hDen.meromorphicAt,hDenOrder,sub_zero,hNum]
    exact (le_min hf ((by exact_mod_cast hd' : (d:WithTop ℤ)≤0).trans
      hConst.meromorphicOrderAt_nonneg)).trans
        (meromorphicOrderAt_add (hM w) hConst.meromorphicAt)

theorem normalizedCompanion_neg_divisor_le_of_simplePoles
    {f : ℂ → ℂ} (hM : Meromorphic f) (p : Finset ℂ)
    (hPoles : ∀ w : ℂ, (((if w∈p then (-1:ℤ) else 0) : ℤ):WithTop ℤ)≤meromorphicOrderAt f w)
    {x : ℂ} (hx : AnalyticAt ℂ f x) (hd : deriv f x≠0) (R : ℝ) (w : ℂ) :
    max 0 (-((divisor (normalizedMeromorphicCompanion f x) (closedBall x R) w):ℝ)) ≤
      if w∈p then 1 else 0 := by
  classical
  let Q := normalizedMeromorphicCompanion f x
  let D := divisor Q (closedBall x R)
  have hQ := meromorphic_normalizedMeromorphicCompanion hM hx
  have hQM : MeromorphicOn Q (closedBall x R) := fun z _ ↦ hQ z
  have hTopx : meromorphicOrderAt Q x≠⊤ := by
    have hX := analyticAt_normalizedMeromorphicCompanion_self hx
    have hOne : Q x=1 := normalizedMeromorphicCompanion_self hd
    rw [hX.meromorphicOrderAt_eq,hX.analyticOrderAt_eq_zero.mpr (by change Q x≠0; rw [hOne]; exact one_ne_zero)]
    simp
  have hTop := hQ.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x,hTopx⟩ w
  let j : ℤ := if w∈p then -1 else 0
  have hj : j≤0 := by unfold j; split_ifs <;> norm_num
  have hJ := meromorphicOrderAt_normalizedCompanion_ge hM hx hd hj (hPoles w)
  have hDiv : j≤D w := by
    by_cases hw : w∈closedBall x R
    · unfold D
      rw [divisor_apply hQM hw]
      change (j:WithTop ℤ)≤meromorphicOrderAt Q w at hJ
      cases ho : meromorphicOrderAt Q w with
      | top => exact (hTop ho).elim
      | coe a =>
        rw [ho] at hJ
        simpa only [WithTop.untop₀_coe,WithTop.coe_le_coe] using hJ
    · have hZero : D w=0 := by
        by_contra hNe
        exact hw (D.supportWithinDomain (Function.mem_support.mpr hNe))
      exact hZero ▸ hj
  apply max_le
  · split_ifs <;> norm_num
  · have hh : (j:ℝ)≤(D w:ℝ) := by exact_mod_cast hDiv
    change -((D w:ℤ):ℝ)≤_
    by_cases hw : w∈p <;> simp [j,hw] at hh ⊢ <;> linarith

end NHBandPoisson
