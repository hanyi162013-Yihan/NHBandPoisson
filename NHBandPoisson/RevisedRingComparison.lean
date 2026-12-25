module

public import NHBandPoisson.RevisedRingWindowTail
public import NHBandPoisson.RevisedOpenGrouping

/-! Group the actual forced subsets by counts, then apply the finite
allocation estimate to the two uncut Kac–Rice insertions. This proves
the periodic column comparison throughout the short-ring range. -/

@[expose] public noncomputable section

open Finset Filter
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {W n k : ℕ} [NeZero n] {δ : ℝ} {z : ℂ}

theorem forced_group (a : Fin W) (z : ℂ) (μ : Fin (k+1) → ℝ) (F : Position (k+1) → ℝ) :
    sumForced a z μ F = (entryVariance W)^Fintype.card (Site W (k+1)) *
      ∑ l : Fin (k+1) → Fin W, multiWeight (‖z‖^2) l * F (μ,fun b ↦ (l b).val) := by
  have hw := Fin.pos a
  unfold multiWeight
  rw [← sum_forced_factorials a (3*W*‖z‖^2) (fun l ↦ F (μ,l)), mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  have hc : Fintype.card (Survivors s) + s.card = Fintype.card (Site W (k+1)) := by
    simp only [Survivors,Fintype.card_subtype_compl,Fintype.card_coe]
    exact Nat.sub_add_cancel (card_le_univ _)
  have he : (entryVariance W)^s.card * (3*W:ℝ)^s.card = 1 := by
    rw [← mul_pow,entryVariance_eq_inv_three_width,inv_mul_cancel₀ (by positivity),one_pow]
  simp only [forcedWeight,survivingWeight]
  rw [← hc,pow_add,mul_pow (3*W:ℝ)]
  conv_lhs => rw [← one_mul (_ * F _),← he]
  ring

omit [NeZero n] in
theorem functional_loss (a t : Fin n → ℕ) (χ : Table (Fin n) → ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    functional Adjacent a t (fun _ ↦ 1) f - functional Adjacent a t χ f =
      functional Adjacent a t (fun B ↦ 1-χ B) f := by
  rw [f.as_sum,map_sum,map_sum,map_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [on_monomial,on_monomial,on_monomial,← mul_sub]
  simp only [mass,mul_sub,sum_sub_distrib]

theorem observed_eq (W : ℕ) (z : ℂ) (μ : Fin n → ℝ) (l : Fin n → Fin W)
    (χ : Table (Fin n) → ℝ) :
    observed W z χ (μ,fun b ↦ (l b).val) =
      functional Adjacent (capacity l) (fun b ↦ capacity l b - 1) χ (rowPolynomial W z μ l) := by
  rw [rowPolynomial,combined,map_add]
  rfl

theorem allocationLoss_eq (W : ℕ) (z : ℂ) (T : ℝ) (μ : Fin n → ℝ) (l : Fin n → Fin W) :
    allocationLoss W z T (μ,fun b ↦ (l b).val) =
      functional Adjacent (capacity l) (fun b ↦ capacity l b - 1)
        (rejected W z T (fun b ↦ (l b).val)) (rowPolynomial W z μ l) := by
  let u : Position n := (μ,fun b ↦ (l b).val)
  rw [allocationLoss,retainedAllocation]
  have h1 : (1 : Table (Fin n) → ℝ) = (fun _ ↦ 1) := rfl
  by_cases h : forcedRegular W z T u
  · rw [Set.indicator_of_mem h,observed_eq,observed_eq,h1,functional_loss]
    have he : rejected W z T (fun b ↦ (l b).val) =
        (fun B ↦ 1-innerMask W z T (columnEta W) B) := funext fun _ ↦ ite_eq_left h
    rw [he]
  · rw [Set.indicator_of_notMem h,sub_zero,observed_eq,h1]
    have he : rejected W z T (fun b ↦ (l b).val) = (fun _ ↦ 1) := funext fun _ ↦ ite_eq_right h
    rw [he]

theorem countBound (hk : 3≤k+1) (hk' : k+1≤W^2) (hs : CountScales W δ (‖z‖^2)) :
    CountBound W k z (countRadius δ) 2 := by
  intro a μ hm
  rw [forced_group,forced_group]
  simp_rw [allocationLoss_eq,observed_eq]
  rw [mul_left_comm (2*(W:ℝ)⁻¹^5)]
  have hv : 0≤entryVariance W := by rw [entryVariance_eq_inv_three_width]; positivity
  exact mul_le_mul_of_nonneg_left (polynomial_tail hk hk' hs hm) (pow_nonneg hv _)

theorem allocation_bound : AllocationBound := by
  intro δ hδ hδ' A hA
  refine ⟨countRadius δ,by unfold countRadius; linarith [energyCap_one hδ],2,by norm_num,?_⟩
  filter_upwards [countScales_eventually hδ hδ',eventually_ge_atTop 3,
    rounding_eventually zero_lt_one A] with W hs hW hsize k hk hkl z hz
  have hsc := hs (‖z‖^2) (sq_nonneg _) hz
  have hlog := zero_le_one.trans hsc.base.log
  have hA' : A*Real.log (2*(W:ℝ)) ≤ W := by
    rw [one_mul] at hsize
    exact (mul_le_mul_of_nonneg_right (by unfold costFactor; linarith : A≤costFactor A) hlog).trans hsize
  have hk' : ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 := by
    linarith only [hkl,mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg W)]
  exact countBound (by omega) (by exact_mod_cast hk') hsc

/-- Periodic comparison in Appendix C.7 with no remaining inputs. -/
theorem ringColumnComparison : RingColumnComparison :=
  ringColumnComparison_of_allocation allocation_bound

end NHBandPoisson.RevisedRing
