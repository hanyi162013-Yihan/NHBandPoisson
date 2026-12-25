module

public import NHBandPoisson.GinibreResetTransferBounds

/-! An arbitrary cut-to-cut transfer crosses at most one fragment of
each greedy interval. The matrix product costs a fixed factor per fragment. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {L k : ℕ}
local notation "F" => Fin (k+1)
local notation "U" => (Matrix F F ℂ)ˣ
local notation "J" => Fin L
local notation "K" => Fin (L+1)

set_option maxHeartbeats 950000 in
theorem ginibreGreedyIntervalTransferGlobal_le (g : J → U)
    (f : GinibreLineInterval L → ℝ) (τ : ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hWithin : ∀ s ∈ ginibreGreedyIntervalPartition f τ, ∀ {a b : K},
      s.val.1 ≤ a → a ≤ b → b ≤ s.val.2 →
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val ≤ B)
    {a b : K} (hab : a ≤ b) :
    ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val ≤
      ((k+1:ℝ)*B)^(ginibreGreedyIntervalCount f τ) := by
  classical
  let S := ginibreGreedyIntervalPartition f τ
  let remain (i : K) := S.filter (fun s ↦ i < s.val.2)
  let C := (k+1:ℝ)*B
  have hk : (1:ℝ) ≤ k+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hBC : B ≤ C := by simpa [C] using mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B)
  have hC : 1 ≤ C := hB.trans hBC
  have hAux (m : ℕ) : ∀ {a b : K}, (remain a).card = m → a ≤ b →
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val ≤ C^m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b hm hab
      rcases lt_or_eq_of_le hab with hab | rfl
      · let i : J := ⟨a.val,lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
        let s := ginibreGreedySiteInterval f τ i
        have hs := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp (ginibreGreedySiteInterval_mem f τ i))
        have ha : s.val.val.1 ≤ a := hs.1
        have hr : a < s.val.val.2 := hs.2
        have hrm : s.val ∈ remain a := Finset.mem_filter.mpr ⟨s.property,hr⟩
        by_cases hbr : b ≤ s.val.val.2
        · have hm₁ : 1 ≤ m := by rw [← hm]; exact Finset.card_pos.mpr ⟨s.val,hrm⟩
          exact (hWithin s.val s.property ha hab.le hbr).trans (hBC.trans (by
            simpa only [pow_one] using pow_le_pow_right₀ hC hm₁))
        · have hrb : s.val.val.2 ≤ b := le_of_lt (not_le.mp hbr)
          have hsub : remain s.val.val.2 ⊂ remain a := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
            · intro t ht
              obtain ⟨htS,ht⟩ := Finset.mem_filter.mp ht
              exact Finset.mem_filter.mpr ⟨htS,hr.trans ht⟩
            · intro he
              have := Finset.mem_filter.mp (he ▸ hrm : s.val ∈ remain s.val.val.2)
              exact (lt_irrefl _ this.2)
          have hdec : (remain s.val.val.2).card < m := hm ▸ Finset.card_lt_card hsub
          have hlast := ih _ hdec rfl hrb
          rw [← ginibreTransferBetweenCuts_mul g hr.le hrb]
          calc
            _ ≤ (k+1:ℝ)*ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a s.val.val.2).val*
                ginibreMatrixTransferSize (ginibreTransferBetweenCuts g s.val.val.2 b).val :=
              ginibreMatrixTransferSize_mul_units_le _ _
            _ ≤ (k+1:ℝ)*B*C^(remain s.val.val.2).card :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hWithin s.val s.property ha hr.le le_rfl)
                (by positivity)) hlast (ginibreMatrixTransferSize_pos _).le (by positivity)
            _ = C^((remain s.val.val.2).card+1) := by rw [pow_succ',show C=(k+1:ℝ)*B from rfl]
            _ ≤ C^m := pow_le_pow_right₀ hC hdec
      · rw [ginibreTransferBetweenCuts_self]
        change max 1 (max ‖(1 : Matrix F F ℂ)‖ ‖(1 : Matrix F F ℂ)⁻¹‖) ≤ C^m
        simpa using (one_le_pow₀ hC (n:=m))
  exact (hAux (remain a).card rfl hab).trans (pow_le_pow_right₀ hC (Finset.card_filter_le _ _))

theorem norm_ginibreGreedyCutVolterra_sub_reset_apply_le (g : J → U)
    (f : GinibreLineInterval L → ℝ) (τ : ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hWithin : ∀ s ∈ ginibreGreedyIntervalPartition f τ, ∀ {a b : K},
      s.val.1 ≤ a → a ≤ b → b ≤ s.val.2 →
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val ≤ B)
    (a b : J × F) :
    ‖(ginibreCutVolterraMatrix (ginibreTransferPrefix g) -
      ginibreResetVolterraMatrix (ginibreTransferPrefix g) (ginibreGreedySiteInterval f τ)
        (fun s ↦ s.val.val.1.val)) a b‖ ≤ ((k+1:ℝ)*B)^(ginibreGreedyIntervalCount f τ) := by
  simp only [Matrix.sub_apply,ginibreCutVolterraMatrix,ginibreResetVolterraMatrix]
  by_cases h : b.1 < a.1
  · by_cases hStart : (ginibreGreedySiteInterval f τ a.1).val.val.1.val ≤ b.1.val
    · simp only [h,hStart,and_self,ite_true,sub_self,norm_zero]
      positivity
    · simp only [h,hStart,false_and,ite_true,ite_false,sub_zero]
      rw [ginibreTransferPrefix_adjoint_mul_inv_adjoint g h.le]
      exact (norm_ginibreTransfer_adjoint_apply_le g _ _ _ _).trans
        (ginibreGreedyIntervalTransferGlobal_le g f τ hB hWithin (show b.1.castSucc ≤ a.1.castSucc from h.le))
  · simp only [h,and_false,ite_false,sub_self,norm_zero]
    positivity

end NHBandPoisson
