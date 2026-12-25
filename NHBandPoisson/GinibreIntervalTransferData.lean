module

public import NHBandPoisson.GinibreFrameRowTransferNorm
public import NHBandPoisson.GinibreFrameIntervalRowProduct
public import NHBandPoisson.GinibreTransferFamilies
public import NHBandPoisson.GinibreDiagonalIntervalExcursion

/-! Matrix products, scalar increments, and prefix maxima use the same
half-open intervals in the cut order. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem sum_ginibreIntervalSlice_eq_cutInterval {L : ℕ} {A : Type*} [AddCommMonoid A]
    (x : Fin L → A) {l r : ℕ} (hr : r≤L) :
    (∑ i, ginibreIntervalSlice x l r hr i)=∑ i∈ginibreCutInterval L l r, x i := by
  classical
  apply Finset.sum_bij (fun i _ ↦ ginibreIntervalSite hr i)
  · intro i _
    apply mem_ginibreCutInterval.mpr
    apply Finset.mem_Ico.mpr
    have hi := i.isLt
    change l≤l+i.val ∧ l+i.val<r
    omega
  · intro i _ j _ he
    apply Fin.ext
    have h := congrArg Fin.val he
    change l+i.val=l+j.val at h
    omega
  · intro j hj
    have h := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp hj)
    refine ⟨⟨j.val-l,by omega⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    change l+(j.val-l)=j.val
    omega
  · intros
    rfl

variable {L k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin L
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "V" => I → ℂ
local notation "T" => GinibreLineInterval L

def ginibreLineIntervalProduct {G : Type*} [Monoid G] (g : J → G) (s : T) : G :=
  (List.ofFn (ginibreIntervalSlice g s.val.1.val s.val.2.val (Nat.le_of_lt_succ s.val.2.isLt))).prod

def ginibreFrameIntervalTransferLog (g : J → U) (s : T) : ℝ :=
  Real.log (ginibreMatrixTransferSize (ginibreLineIntervalProduct g s).val)

theorem ginibreFrameIntervalTransferLog_nonneg (g : J → U) (s : T) :
    0≤ginibreFrameIntervalTransferLog g s := Real.log_nonneg (one_le_ginibreMatrixTransferSize _)

theorem ginibreFrameIntervalTransferPrefixMaximum_nonneg (g : J → U) (s : T) :
    0≤ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog g) s := by
  have hs : s∈ginibreLineIntervalPrefixes s := by simp [ginibreLineIntervalPrefixes]
  exact (ginibreFrameIntervalTransferLog_nonneg g s).trans
    (Finset.le_sup' (f:=ginibreFrameIntervalTransferLog g) hs)

def ginibreLineIntervalScalarCoordinates (d : J → ℝ) : EuclideanSpace ℝ (J × Fin 1) :=
  WithLp.toLp 2 (fun p ↦ d p.1)

theorem abs_sum_ginibreLineIntervalSlice_le_excursion (d : J → ℝ) (s : T)
    {r : ℕ} (hr : r≤s.val.2.val) :
    |∑ i, ginibreIntervalSlice d s.val.1.val r (hr.trans (Nat.le_of_lt_succ s.val.2.isLt)) i|≤
      ginibreCutIntervalExcursion (ginibreLineIntervalScalarCoordinates d) (ginibreLineIntervalSites s) := by
  let t : Fin (L+1) := ⟨r,Nat.lt_succ_of_le (hr.trans (Nat.le_of_lt_succ s.val.2.isLt))⟩
  have h := Finset.le_sup' (f:=fun u : Fin (L+1) ↦ |ginibreScalarCutIntervalSum
    (ginibreLineIntervalScalarCoordinates d) (ginibreCutIntervalInitialSegment (ginibreLineIntervalSites s) u)|)
    (Finset.mem_univ t)
  rw [sum_ginibreIntervalSlice_eq_cutInterval]
  change _≤ginibreCutIntervalExcursion (ginibreLineIntervalScalarCoordinates d) (ginibreLineIntervalSites s)
  apply le_trans _ h
  have hEq : ginibreCutIntervalInitialSegment (ginibreLineIntervalSites s) t =
      ginibreCutInterval L s.val.1.val r := by
    ext i
    simp only [ginibreCutIntervalInitialSegment,ginibreLineIntervalSites,Finset.mem_filter,
      mem_ginibreCutInterval,Finset.mem_Ico]
    change (_ ∧ _ ) ∧ i.val<r ↔ _
    omega
  rw [hEq]
  rfl

theorem norm_ginibreIntervalPrefix_inverse_le (g : J → U) (s : T)
    {r : ℕ} (hl : s.val.1.val≤r) (hr : r≤s.val.2.val) :
    let P := (List.ofFn (ginibreIntervalSlice g s.val.1.val r
      (hr.trans (Nat.le_of_lt_succ s.val.2.isLt)))).prod
    ‖(P⁻¹:U).val‖≤Real.exp (ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog g) s) := by
  intro P
  rcases lt_or_eq_of_le hl with hlt | he
  · let t : T := ⟨(s.val.1,⟨r,Nat.lt_succ_of_le (hr.trans (Nat.le_of_lt_succ s.val.2.isLt))⟩),hlt⟩
    have ht : t∈ginibreLineIntervalPrefixes s := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,rfl,?_⟩
      exact hr
    have h := Finset.le_sup' (f:=ginibreFrameIntervalTransferLog g) ht
    have hP : P=ginibreLineIntervalProduct g t := rfl
    rw [hP,ginibreFrameMatrixUnits_inv_val]
    have hb := Real.exp_le_exp.mpr h
    change Real.exp (Real.log (ginibreMatrixTransferSize (ginibreLineIntervalProduct g t).val))≤_ at hb
    rw [Real.exp_log (ginibreMatrixTransferSize_pos _)] at hb
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
  · have hP : P=1 := by
      unfold P
      have hz : r-s.val.1.val=0 := by omega
      rw [List.ofFn_congr hz]
      rfl
    rw [hP,inv_one,Units.val_one]
    have h1 : ‖(1:M)‖≤1 := by
      apply (Matrix.norm_le_iff zero_le_one).mpr
      intro i j
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    exact h1.trans (Real.one_le_exp_iff.mpr (ginibreFrameIntervalTransferPrefixMaximum_nonneg g s))

end NHBandPoisson
