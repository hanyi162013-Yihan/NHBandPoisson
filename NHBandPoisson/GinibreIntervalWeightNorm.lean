module

public import NHBandPoisson.GinibreIntervalTransferData
public import NHBandPoisson.GinibreComplexIntervalSketch

/-! The normalized closing weight over an interval is controlled by
its diagonal excursion and the inverse transfer on a leading prefix. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {L k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin L
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "T" => GinibreLineInterval L

def ginibreLineIntervalLeftSite (s : T) : J :=
  ⟨s.val.1.val,(show s.val.1.val<s.val.2.val from s.property).trans_le (Nat.le_of_lt_succ s.val.2.isLt)⟩

theorem norm_ginibreFrameRowPrefixWeight_mul_cutInverse_le
    (B : J → U) (d : J → ℝ) (s : T) (i : J) (hi : i∈ginibreLineIntervalSites s) :
    ‖ginibreFrameRowPrefixWeight B d i*
        ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)‖≤
      Real.exp (ginibreCutIntervalExcursion (ginibreLineIntervalScalarCoordinates d)
        (ginibreLineIntervalSites s)+ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog B) s) := by
  let l := s.val.1.val
  let r := s.val.2.val
  have hL : l<L := (ginibreLineIntervalLeftSite s).isLt
  have hr : r≤L := Nat.le_of_lt_succ s.val.2.isLt
  have hI := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp hi)
  let t : Fin (r-l) := ⟨i.val-l,by omega⟩
  have ht : ginibreIntervalSite hr t=i := by apply Fin.ext; change l+(i.val-l)=i.val; omega
  let D := ginibreCutIntervalExcursion (ginibreLineIntervalScalarCoordinates d) (ginibreLineIntervalSites s)
  let P := ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog B) s
  rw [← ht]
  change ‖ginibreFrameRowPrefixWeight B d (ginibreIntervalSite hr t) *
    ginibreFrameRowPrefixWeightInverse B d ⟨l,hL⟩‖≤Real.exp (D+P)
  rw [ginibreFrameRowPrefixWeight_mul_cutInverse B d hL hr t]
  unfold ginibreFrameRowPrefixWeight
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_add]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_nonneg _)
  · apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    have h : l+t.val≤s.val.2.val := by
      change l+(i.val-l)≤r
      omega
    have ht' := abs_sum_ginibreLineIntervalSlice_le_excursion d s h
    change _≤D at ht'
    rw [← List.sum_ofFn,ofFn_ginibreIntervalSlice_prefix,List.sum_ofFn]
    exact ht'
  · rw [ofFn_ginibreIntervalSlice_prefix]
    have hLo : s.val.1.val≤l+t.val := Nat.le_add_right _ _
    have hHi : l+t.val≤s.val.2.val := by
      change l+(i.val-l)≤r
      omega
    exact norm_ginibreIntervalPrefix_inverse_le B s hLo hHi

theorem norm_ginibreFrameIntervalWeight_column_le
    (B : J → U) (d : J → ℝ) (s : T) (i : J) (hi : i∈ginibreLineIntervalSites s) (j : I) :
    ‖ginibreComplexVectorRealification (fun a ↦
        (ginibreFrameRowPrefixWeight B d i*
          ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)) a j)‖≤
      Real.sqrt (k:ℝ)*Real.exp (ginibreCutIntervalExcursion (ginibreLineIntervalScalarCoordinates d)
        (ginibreLineIntervalSites s)+ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog B) s) := by
  let A := ginibreFrameRowPrefixWeight B d i*
    ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)
  let e := Real.exp (ginibreCutIntervalExcursion (ginibreLineIntervalScalarCoordinates d)
        (ginibreLineIntervalSites s)+ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog B) s)
  change ‖ginibreComplexVectorRealification (fun a ↦ A a j)‖≤Real.sqrt (k:ℝ)*e
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold e; positivity)).mp
  rw [norm_sq_ginibreComplexVectorRealification,mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
  have hA : ‖A‖≤e := norm_ginibreFrameRowPrefixWeight_mul_cutInverse_le B d s i hi
  refine (Finset.sum_le_sum (g:=fun _ : I ↦ e^2) fun a _ ↦ ?_).trans_eq ?_
  · exact pow_le_pow_left₀ (norm_nonneg _) ((Matrix.norm_entry_le_entrywise_sup_norm A).trans hA) 2
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end NHBandPoisson
