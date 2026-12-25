module

public import NHBandPoisson.CompanionPoleMultiplicity

/-! The derivative of a meromorphic function with simple poles has at
most double poles at the same points. -/

@[expose] public section

open Filter Metric Set MeromorphicOn
open scoped BigOperators Topology Classical

namespace NHBandPoisson

theorem meromorphicOrderAt_deriv_ge_zero {f : ℂ → ℂ} {w : ℂ}
    (hM : MeromorphicAt f w) (h : 0≤meromorphicOrderAt f w) : 0≤meromorphicOrderAt (deriv f) w := by
  obtain ⟨g,hg,he⟩ := hM.meromorphicOrderAt_nonneg_iff.mp h
  rw [meromorphicOrderAt_congr he.nhdsNE_deriv]
  exact hg.deriv.meromorphicOrderAt_nonneg

theorem meromorphicOrderAt_deriv_ge_of_simplePoles {f : ℂ → ℂ} (hM : Meromorphic f)
    (p : Finset ℂ)
    (hPoles : ∀ w : ℂ, (((if w∈p then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt f w)
    (w : ℂ) :
    (((if w∈p then (-2:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt (deriv f) w := by
  have hw := hPoles w
  by_cases hp : w∈p
  · rw [if_pos hp] at hw ⊢
    by_cases hN : 0≤meromorphicOrderAt f w
    · have hTwo : ((-2:ℤ):WithTop ℤ)≤0 := by exact_mod_cast (show (-2:ℤ)≤0 by decide)
      exact hTwo.trans (meromorphicOrderAt_deriv_ge_zero (hM w) hN)
    · have hEq : meromorphicOrderAt f w=((-1:ℤ):WithTop ℤ) := by
        cases ho : meromorphicOrderAt f w with
        | top => exact (hN (by simp [ho])).elim
        | coe n =>
          rw [ho] at hw hN
          have hLow : -1≤n := by exact_mod_cast hw
          have hHigh : n<0 := by
            exact_mod_cast (lt_of_not_ge hN : (n:WithTop ℤ)<0)
          have he : n=(-1:ℤ) := by omega
          simp [he]
      rw [meromorphicOrderAt_deriv_eq_sub_one (n := (-1:ℤ)) (by norm_num) hEq]
      norm_num
  · rw [if_neg hp] at hw ⊢
    exact meromorphicOrderAt_deriv_ge_zero (hM w) hw

theorem neg_divisorMass_deriv_le_of_simplePoles {f : ℂ → ℂ} (hM : Meromorphic f)
    (p : Finset ℂ)
    (hPoles : ∀ w : ℂ, (((if w∈p then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt f w)
    (hN : ∃ w, meromorphicOrderAt (deriv f) w≠⊤) (c : ℂ) (R : ℝ) :
    let U := closedBall c R
    let D := divisor (deriv f) U
    let s := (D.finiteSupport (isCompact_closedBall c R)).toFinset
    (∑ u ∈ s, max 0 (-(D u:ℝ)))≤2*((p.filter (fun w ↦ w∈U)).card:ℝ) := by
  classical
  intro U D s
  have hDM : MeromorphicOn (deriv f) U := fun w _ ↦ (hM w).deriv
  have hTop := hM.deriv.exists_meromorphicOrderAt_ne_top_iff_forall.mp hN
  have hBound (w : ℂ) (hw : w∈s) :
      max 0 (-(D w:ℝ))≤(if w∈p ∧ w∈U then 2 else 0) := by
    have hU : w∈U := D.supportWithinDomain
      ((D.finiteSupport (isCompact_closedBall c R)).mem_toFinset.mp hw)
    let j : ℤ := if w∈p then -2 else 0
    have hJ : (j:WithTop ℤ)≤meromorphicOrderAt (deriv f) w :=
      meromorphicOrderAt_deriv_ge_of_simplePoles hM p hPoles w
    have hDiv : j≤D w := by
      unfold D
      rw [divisor_apply hDM hU]
      cases ho : meromorphicOrderAt (deriv f) w with
      | top => exact (hTop w ho).elim
      | coe n =>
        rw [ho] at hJ
        simpa only [WithTop.untop₀_coe,WithTop.coe_le_coe] using hJ
    have hReal : (j:ℝ)≤(D w:ℝ) := by exact_mod_cast hDiv
    by_cases hp : w∈p
    · rw [if_pos ⟨hp,hU⟩]
      apply max_le (by norm_num)
      simp only [j,if_pos hp,Int.cast_neg,Int.cast_ofNat] at hReal
      linarith
    · rw [if_neg (fun h ↦ hp h.1)]
      apply max_le le_rfl
      simp only [j,if_neg hp,Int.cast_zero] at hReal
      linarith
  calc
    _ ≤ ∑ u ∈ s, if u∈p ∧ u∈U then (2:ℝ) else 0 := Finset.sum_le_sum hBound
    _ = 2*((s.filter fun w ↦ w∈p ∧ w∈U).card:ℝ) := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast (Finset.card_le_card (s := s.filter fun w ↦ w∈p ∧ w∈U)
        (t := p.filter fun w ↦ w∈U) (fun w hw ↦ Finset.mem_filter.mpr (Finset.mem_filter.mp hw).2))

end NHBandPoisson
