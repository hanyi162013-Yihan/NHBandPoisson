module

public import NHBandPoisson.GinibreGreedyIntervals
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

/-! Removing the incoming transfer at each reset factors the difference
of the Volterra inverses through one vector per interval. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} {F C : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin L
local notation "M" => Matrix F F ℂ
local notation "N" => J × F

def ginibreCutVolterraMatrix (H : J → M) : Matrix N N ℂ :=
  fun a b ↦ if b.1 < a.1 then ((H a.1)ᴴ*(H b.1)⁻¹ᴴ) a.2 b.2 else 0

def ginibreResetVolterraMatrix (H : J → M) (label : J → C) (start : C → ℕ) : Matrix N N ℂ :=
  fun a b ↦ if start (label a.1) ≤ b.1.val ∧ b.1 < a.1 then
    ((H a.1)ᴴ*(H b.1)⁻¹ᴴ) a.2 b.2 else 0

def ginibreVolterraIncomingLeft [DecidableEq C] (H : J → M) (label : J → C) :
    Matrix N (C × F) ℂ :=
  fun a q ↦ if q.1 = label a.1 then (H a.1)ᴴ a.2 q.2 else 0

def ginibreVolterraIncomingRight (H : J → M) (start : C → ℕ) : Matrix (C × F) N ℂ :=
  fun q b ↦ if b.1.val < start q.1 then (H b.1)⁻¹ᴴ q.2 b.2 else 0

theorem ginibreCutVolterraMatrix_sub_reset
    [Fintype C] [DecidableEq C] (H : J → M) (label : J → C) (start : C → ℕ)
    (hStart : ∀ i, start (label i) ≤ i.val) :
    ginibreCutVolterraMatrix H - ginibreResetVolterraMatrix H label start =
      ginibreVolterraIncomingLeft H label * ginibreVolterraIncomingRight H start := by
  ext a b
  have hP : (ginibreVolterraIncomingLeft H label*ginibreVolterraIncomingRight H start) a b =
      if b.1.val < start (label a.1) then ((H a.1)ᴴ*(H b.1)⁻¹ᴴ) a.2 b.2 else 0 := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (label a.1)]
    · by_cases h : b.1.val < start (label a.1)
      · simp only [ginibreVolterraIncomingLeft,ginibreVolterraIncomingRight,ite_true,
          ite_eq_left h,Matrix.mul_apply]
      · simp only [ginibreVolterraIncomingRight,ite_eq_right h,mul_zero,Finset.sum_const_zero]
    · intro c _ hc
      simp only [ginibreVolterraIncomingLeft,ite_eq_right hc,zero_mul,Finset.sum_const_zero]
    · simp
  rw [hP]
  simp only [Matrix.sub_apply,ginibreCutVolterraMatrix,ginibreResetVolterraMatrix]
  by_cases h : b.1.val < start (label a.1)
  · have hlt : b.1 < a.1 := h.trans_le (hStart a.1)
    simp [h,not_le_of_gt h,hlt]
  · by_cases hlt : b.1 < a.1
    · simp [h,not_lt.mp h,hlt]
    · simp [h,hlt]

theorem rank_ginibreCutVolterraMatrix_sub_reset_le
    [Fintype C] [DecidableEq C] (H : J → M) (label : J → C) (start : C → ℕ)
    (hStart : ∀ i, start (label i) ≤ i.val) :
    (ginibreCutVolterraMatrix H-ginibreResetVolterraMatrix H label start).rank ≤
      Fintype.card C*Fintype.card F := by
  rw [ginibreCutVolterraMatrix_sub_reset H label start hStart]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_prod _ _))

theorem rank_ginibreResidualVolterra_sub_reset_le
    [Fintype C] [DecidableEq C] (H : J → M) (label : J → C) (start : C → ℕ)
    (hStart : ∀ i, start (label i) ≤ i.val) (M₀ : Matrix N N ℂ) :
    let B := M₀*(ginibreCutVolterraMatrix H-ginibreResetVolterraMatrix H label start)
    (Matrix.fromBlocks (0 : Matrix N N ℂ) B (-Bᴴ) (0 : Matrix N N ℂ)).rank ≤
      2*(Fintype.card C*Fintype.card F) := by
  intro B
  let X := M₀*ginibreVolterraIncomingLeft H label
  let Y := ginibreVolterraIncomingRight H start
  have hB : B=X*Y := by unfold B; rw [ginibreCutVolterraMatrix_sub_reset H label start hStart]; simp [X,Y,Matrix.mul_assoc]
  have hE : Matrix.fromBlocks (0 : Matrix N N ℂ) B (-Bᴴ) (0 : Matrix N N ℂ) =
      (Matrix.fromBlocks X 0 0 Yᴴ)*(Matrix.fromBlocks 0 Y (-Xᴴ) 0) := by
    rw [Matrix.fromBlocks_multiply,hB,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.mul_neg,neg_zero]
  rw [hE]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
  rw [Fintype.card_sum,Fintype.card_prod,two_mul]

def ginibreGreedySiteInterval (f : GinibreLineInterval L → ℝ) (τ : ℝ) (i : J) :
    {s // s ∈ ginibreGreedyIntervalPartition f τ} :=
  ⟨((ginibreGreedyIntervalPartition_spec f τ).2.1 i).choose,
    ((ginibreGreedyIntervalPartition_spec f τ).2.1 i).choose_spec.1⟩

theorem ginibreGreedySiteInterval_mem (f : GinibreLineInterval L → ℝ) (τ : ℝ) (i : J) :
    i ∈ ginibreLineIntervalSites (ginibreGreedySiteInterval f τ i).val :=
  ((ginibreGreedyIntervalPartition_spec f τ).2.1 i).choose_spec.2

theorem ginibreGreedySiteInterval_start_le (f : GinibreLineInterval L → ℝ) (τ : ℝ) (i : J) :
    ((ginibreGreedySiteInterval f τ i).val.val.1 : ℕ) ≤ i.val :=
  (Finset.mem_Ico.mp (mem_ginibreCutInterval.mp (ginibreGreedySiteInterval_mem f τ i))).1

theorem rank_ginibreResidualVolterra_greedy_reset_le (H : J → M)
    (f : GinibreLineInterval L → ℝ) (τ : ℝ) (M₀ : Matrix N N ℂ) :
    let R₀ := ginibreResetVolterraMatrix H (ginibreGreedySiteInterval f τ) (fun s ↦ s.val.val.1.val)
    let B := M₀*(ginibreCutVolterraMatrix H-R₀)
    (Matrix.fromBlocks (0 : Matrix N N ℂ) B (-Bᴴ) (0 : Matrix N N ℂ)).rank ≤
      2*(ginibreGreedyIntervalCount f τ*Fintype.card F) := by
  classical
  intro R₀ B
  have h := rank_ginibreResidualVolterra_sub_reset_le H (ginibreGreedySiteInterval f τ)
    (fun s ↦ s.val.val.1.val) (ginibreGreedySiteInterval_start_le f τ) M₀
  simpa only [Fintype.card_coe,ginibreGreedyIntervalCount,R₀,B] using h

end NHBandPoisson
