module

public import NHBandPoisson.GinibreGreedyIntervals
public import NHBandPoisson.GinibreIntervalTransferData
public import NHBandPoisson.GinibreCayleyMetricBounds

/-! Inside a greedy piece, a transfer is the ratio of two transfers from
the initial cut. The endpoint overshoot uses just one extra factor. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {L k : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U" => Mˣ
local notation "J" => Fin (L+1)
local notation "T" => GinibreLineInterval L

theorem ginibreMatrixTransferSize_mul_units_le (A B : U) :
    ginibreMatrixTransferSize (A*B).val≤(k+1:ℝ)*
      ginibreMatrixTransferSize A.val*ginibreMatrixTransferSize B.val := by
  let a := ginibreMatrixTransferSize A.val
  let b := ginibreMatrixTransferSize B.val
  have ha : 1≤a := one_le_ginibreMatrixTransferSize _
  have hb : 1≤b := one_le_ginibreMatrixTransferSize _
  have hk : (1:ℝ)≤k+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  change max 1 (max ‖(A*B).val‖ ‖(A*B).val⁻¹‖)≤(k+1:ℝ)*a*b
  apply max_le
  · calc
      (1:ℝ)=1*1*1 := by norm_num
      _≤_ := by gcongr
  apply max_le
  · rw [Units.val_mul]
    refine (norm_mul_matrix_entrywise_le A.val B.val).trans ?_
    rw [Nat.cast_succ]
    have h₁ : ‖A.val‖≤a := le_trans (le_max_left _ _) (le_max_right _ _)
    have h₂ : ‖B.val‖≤b := le_trans (le_max_left _ _) (le_max_right _ _)
    gcongr
  · rw [← ginibreFrameMatrixUnits_inv_val, _root_.mul_inv_rev, Units.val_mul,
      ginibreFrameMatrixUnits_inv_val B,ginibreFrameMatrixUnits_inv_val A]
    refine (norm_mul_matrix_entrywise_le B.val⁻¹ A.val⁻¹).trans ?_
    rw [Nat.cast_succ]
    have h₁ : ‖A.val⁻¹‖≤a := le_trans (le_max_right _ _) (le_max_right _ _)
    have h₂ : ‖B.val⁻¹‖≤b := le_trans (le_max_right _ _) (le_max_right _ _)
    exact (by gcongr : (k+1:ℝ)*‖B.val⁻¹‖*‖A.val⁻¹‖≤(k+1:ℝ)*b*a).trans_eq (by ring)

theorem ginibreMatrixTransferSize_inv_units (A : U) :
    ginibreMatrixTransferSize (A⁻¹ : U).val=ginibreMatrixTransferSize A.val := by
  have h₁ := ginibreFrameMatrixUnits_inv_val A
  have h₂ := (ginibreFrameMatrixUnits_inv_val (A⁻¹ : U)).symm
  rw [inv_inv] at h₂
  change max 1 (max ‖(A⁻¹:U).val‖ ‖(A⁻¹:U).val⁻¹‖)=_
  rw [h₂,h₁,max_comm ‖A.val⁻¹‖ ‖A.val‖]
  rfl

def ginibreTransferBetweenCuts (g : Fin L → U) (a b : J) : U :=
  (List.ofFn (ginibreIntervalSlice g a.val b.val (Nat.le_of_lt_succ b.isLt))).prod

theorem ginibreTransferBetweenCuts_self (g : Fin L → U) (a : J) :
    ginibreTransferBetweenCuts g a a=1 := by
  unfold ginibreTransferBetweenCuts
  rw [List.ofFn_congr (Nat.sub_self a.val)]
  rfl

theorem ginibreTransferBetweenCuts_mul (g : Fin L → U) {a b c : J} (hab : a≤b) (hbc : b≤c) :
    ginibreTransferBetweenCuts g a b*ginibreTransferBetweenCuts g b c=
      ginibreTransferBetweenCuts g a c :=
  prod_ginibreIntervalSlice_mul g hab hbc _

theorem ginibreTransferBetweenCuts_oneSite (g : Fin L → U) {a b : J} (h : b.val=a.val+1) :
    ginibreTransferBetweenCuts g a b=g ⟨a.val,by have _hb := b.isLt; omega⟩ := by
  unfold ginibreTransferBetweenCuts
  have he : b.val-a.val=1 := by omega
  rw [List.ofFn_congr he,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
  rfl

set_option maxHeartbeats 1100000 in
theorem ginibreGreedyIntervalTransferWithin_le (g : Fin L → U) {τ B : ℝ} (hτ : 0≤τ) (hB : 1≤B)
    (hg : ∀ i, ginibreMatrixTransferSize (g i).val≤B)
    {s : T} (hs : s∈ginibreGreedyIntervalPartition (ginibreFrameIntervalTransferLog g) τ)
    {a b : J} (ha : s.val.1≤a) (hab : a≤b) (hb : b≤s.val.2) :
    ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val≤
      (k+1:ℝ)*((k+1:ℝ)*Real.exp τ*B)^2 := by
  let l := s.val.1
  let r := s.val.2
  let D := (k+1:ℝ)*Real.exp τ*B
  have hK : (1:ℝ)≤k+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hE : 1≤Real.exp τ := Real.one_le_exp_iff.mpr hτ
  have hED : Real.exp τ≤D := by
    calc
      Real.exp τ=1*Real.exp τ*1 := by ring
      _≤_ := by unfold D; gcongr
  have hStrict (t : J) (hl : l≤t) (htr : t<r) :
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g l t).val≤Real.exp τ := by
    rcases lt_or_eq_of_le hl with hl | he
    · let u : T := ⟨(l,t),hl⟩
      have h := (ginibreGreedyIntervalPartition_spec (ginibreFrameIntervalTransferLog g) τ).2.2
        s hs u rfl htr
      change Real.log (ginibreMatrixTransferSize (ginibreTransferBetweenCuts g l t).val)≤τ at h
      exact (Real.log_le_iff_le_exp (ginibreMatrixTransferSize_pos _)).mp h
    · rw [← he,ginibreTransferBetweenCuts_self]
      simpa [ginibreMatrixTransferSize,Units.val_one] using hE
  have hPref (t : J) (hl : l≤t) (htr : t≤r) :
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g l t).val≤D := by
    rcases lt_or_eq_of_le htr with htr | rfl
    · exact (hStrict t hl htr).trans hED
    · have hr : l.val<r.val := s.property
      let t : J := ⟨r.val-1,by have h := r.isLt; omega⟩
      have ht : l≤t := show l.val≤r.val-1 by omega
      have htr : t<r := show r.val-1<r.val by omega
      have hSite : r.val=t.val+1 := by change r.val=r.val-1+1; omega
      rw [← ginibreTransferBetweenCuts_mul g ht htr.le,ginibreTransferBetweenCuts_oneSite g hSite]
      refine (ginibreMatrixTransferSize_mul_units_le _ _).trans ?_
      unfold D
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hStrict t ht htr) (by positivity))
        (hg _) (ginibreMatrixTransferSize_pos _).le (by positivity)
  have hProd := ginibreTransferBetweenCuts_mul g ha hab
  have hRatio : ginibreTransferBetweenCuts g a b=
      (ginibreTransferBetweenCuts g l a)⁻¹*ginibreTransferBetweenCuts g l b := by
    rw [← hProd,← mul_assoc,inv_mul_cancel,one_mul]
  rw [hRatio]
  refine (ginibreMatrixTransferSize_mul_units_le _ _).trans ?_
  rw [ginibreMatrixTransferSize_inv_units,pow_two,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hPref a ha (hab.trans hb)) (by positivity))
    (hPref b (ha.trans hab) hb) (ginibreMatrixTransferSize_pos _).le
    (mul_nonneg (by positivity) ((Real.exp_pos _).le.trans hED))

end NHBandPoisson
