module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

/-! Independent counting and exponential tilting for the bad rows in Appendix D. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- Independent finite row draws with mass at most one have exponential
bad-count moment at most two to the number of rows. -/
theorem kernelIndependentBadCount_expMoment_le_finsets {I T : Type*} [Fintype I] [DecidableEq I]
    (S : I → Finset T) (w : I → T → ℝ) (bad : I → T → Bool) (s : ℝ)
    (hn : ∀ i x, x ∈ S i → 0 ≤ w i x) (hw : ∀ i, ∑ x ∈ S i, w i x ≤ 1)
    (hb : ∀ i, (∑ x ∈ S i, if bad i x then w i x else 0) ≤ Real.exp (-s)) :
    (∑ x ∈ Fintype.piFinset S, (∏ i, w i (x i)) * Real.exp (s * ∑ i, if bad i (x i) then 1 else 0)) ≤
      (2 : ℝ) ^ Fintype.card I := by
  classical
  let F (i : I) (x : T) := w i x * Real.exp (s * (if bad i x then (1 : ℝ) else 0))
  have hfact : (∑ x ∈ Fintype.piFinset S, (∏ i, w i (x i)) * Real.exp (s * ∑ i, if bad i (x i) then 1 else 0)) =
      ∏ i, ∑ x ∈ S i, F i x := by
    rw [Finset.prod_univ_sum S F]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  have hF (i) (x) (hx : x∈S i) : 0 ≤ F i x := mul_nonneg (hn i x hx) (Real.exp_pos _).le
  have hrow i : (∑ x ∈ S i, F i x) ≤ 2 := by
    calc
      _ ≤ ∑ x ∈ S i, (w i x + (if bad i x then w i x else 0) * Real.exp s) := by
        apply Finset.sum_le_sum
        intro x hx
        cases h : bad i x <;> simp [F,h,hn i x hx]
      _ = (∑ x ∈ S i, w i x) + (∑ x ∈ S i, if bad i x then w i x else 0) * Real.exp s := by
        rw [Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ 1 + Real.exp (-s) * Real.exp s :=
        add_le_add (hw i) (mul_le_mul_of_nonneg_right (hb i) (Real.exp_pos s).le)
      _ = 2 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]; norm_num
  have hTwo : (∏ _ : I, (2 : ℝ)) = (2 : ℝ)^Fintype.card I := by simp
  rw [hfact, ← hTwo]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg (fun x hx ↦ hF i x hx)) (fun i _ ↦ hrow i)

/-- A product of independent row draws has exponential bad-count moment at
most two to the number of rows if every bad row probability is at most
the reciprocal of the moment parameter. -/
theorem kernelIndependentBadCount_expMoment_le {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]
    (w : I → T → ℝ) (bad : I → T → Bool) (s : ℝ)
    (hn : ∀ i x, 0 ≤ w i x) (hw : ∀ i, ∑ x, w i x = 1)
    (hb : ∀ i, (∑ x, if bad i x then w i x else 0) ≤ Real.exp (-s)) :
    (∑ x : I → T, (∏ i, w i (x i)) * Real.exp (s * ∑ i, if bad i (x i) then 1 else 0)) ≤
      (2 : ℝ) ^ Fintype.card I := by
  simpa only [Fintype.piFinset_univ] using kernelIndependentBadCount_expMoment_le_finsets
    (fun _ : I ↦ (Finset.univ : Finset T)) w bad s (fun i x _ ↦ hn i x) (fun i ↦ (hw i).le) hb

/-- A bound on the change of density transfers the reference exponential
moment to an expectation of the bad-count statistic by Jensen's inequality. -/
theorem kernelTiltedBadCount_mean_le {T : Type*} [Fintype T]
    (v w X : T → ℝ) {s C D : ℝ} (hs : 0 < s)
    (hn : ∀ x, 0 ≤ v x) (hv : ∑ x, v x = 1)
    (hdom : ∀ x, v x ≤ Real.exp C * w x)
    (hmom : (∑ x, w x * Real.exp (s * X x)) ≤ Real.exp D) :
    (∑ x, v x * X x) ≤ (C + D) / s := by
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := v)
    (p := fun x ↦ s * X x) (fun x _ ↦ hn x) hv (fun x _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have he : (∑ x, v x * (s * X x)) = s * ∑ x, v x * X x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he] at hJ
  have hT : Real.exp (s * ∑ x, v x * X x) ≤ Real.exp (C+D) := by
    refine hJ.trans ?_
    calc
      _ ≤ ∑ x, Real.exp C * (w x * Real.exp (s * X x)) := by
        apply Finset.sum_le_sum
        intro x _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom x) (Real.exp_pos _).le
      _ = Real.exp C * ∑ x, w x * Real.exp (s * X x) := (Finset.mul_sum ..).symm
      _ ≤ Real.exp C * Real.exp D := mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
      _ = _ := (Real.exp_add C D).symm
  exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using Real.exp_le_exp.mp hT)

end NHBandPoisson
