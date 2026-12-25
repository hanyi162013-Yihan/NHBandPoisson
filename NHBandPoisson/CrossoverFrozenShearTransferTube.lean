module

public import NHBandPoisson.CrossoverFrameClosingTubeBounds
public import NHBandPoisson.GinibreFrameHierarchicalTransferMGF
public import NHBandPoisson.GinibreFrameTransferDensityMoments
public import NHBandPoisson.GinibreFramePrefixShearBounds

/-! The regression tube can be expressed through the existing
hierarchical transfer and additive diagonal interval controls. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "X" => Fin n → HermitianMatrixCoordinates k

theorem abs_ginibreFrameClosingRowLogDiagonal_prefix_le_support
    (a : Fin n → ℝ) (i : J) :
    |∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j| ≤
      ginibreScalarDiagonalIntervalSupport 1 a / 2 := by
  let s := ginibreCutInterval (n + 1) 0 i.val
  have hs : s ∈ ginibreCutIntervals (n + 1) := ⟨0, i.val, i.isLt.le, rfl⟩
  have h := sum_abs_ginibreScalarCutIntervalSum_le_support
    (ginibreScalarDiagonalSiteReadout a) {s} 1 (by simp)
    (fun t ht ↦ (Finset.mem_singleton.mp ht).symm ▸ hs) (by simp)
  simp only [Finset.sum_singleton] at h
  have hSet : s = prefixBonds i := by
    ext j
    simp [s, prefixBonds]
  have hTerm (j : J) : ginibreFrameClosingRowLogDiagonal a j =
      (ginibreScalarDiagonalSiteReadout a) (j, 0) / 2 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (J × Fin 1) ↦ v (j, 0))
      (ginibreLineIntervalScalarCoordinates_logDiag a)
    change ginibreFrameClosingRowLogDiagonal a j =
      (1 / 2 : ℝ) * (ginibreScalarDiagonalSiteReadout a) (j, 0) at h
    rw [h]
    ring
  rw [sum_ginibreFramePrefix_eq_sum_prefixBonds]
  simp_rw [hTerm, ← Finset.sum_div]
  rw [← hSet, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem ginibreMatrixTransferSize_closedPrefix_le_exp (x : X) (i : J) :
    let B (j : J) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x j)
    ginibreMatrixTransferSize ((List.ofFn (ginibreFramePrefix B i)).prod : Mˣ).val ≤
      Real.exp (ginibreFrameClosedDisjointTransferLog 1 x) := by
  intro B
  let P := (List.ofFn (ginibreFramePrefix B i)).prod
  by_cases hi : i.val = 0
  · have hP : P = 1 := by
      unfold P
      have hnil : List.ofFn (ginibreFramePrefix B i) = [] :=
        List.length_eq_zero_iff.mp (by simp [hi])
      rw [hnil, List.prod_nil]
    rw [show ((List.ofFn (ginibreFramePrefix B i)).prod : Mˣ) = P from rfl, hP, Units.val_one,
      ginibreMatrixTransferSize, inv_one]
    have h1 : ‖(1 : M)‖ ≤ 1 :=
      (Matrix.norm_le_iff (by norm_num)).mpr norm_ginibreFrameOne_entry_le
    apply max_le
    · exact Real.one_le_exp_iff.mpr (ginibreFrameClosedDisjointTransferLog_nonneg 1 x)
    · rw [max_self]
      exact h1.trans (Real.one_le_exp_iff.mpr (ginibreFrameClosedDisjointTransferLog_nonneg 1 x))
  · let s : GinibreLineInterval (n + 1) := ⟨(0, i.castSucc), Nat.pos_of_ne_zero hi⟩
    have hI : ginibreLineIntervalProduct B s = P :=
      congrArg (fun f ↦ (List.ofFn f).prod) (ginibreIntervalSlice_zero_eq_prefix B i)
    have hs : ({s} : Finset (GinibreLineInterval (n + 1))) ∈ ginibreDisjointLineIntervalFamilies (n + 1) 1 :=
      mem_ginibreDisjointLineIntervalFamilies.mpr ⟨by simp, by simp⟩
    have hLog : ginibreFrameClosedIntervalTransferLog x s ≤ ginibreFrameClosedDisjointTransferLog 1 x := by
      simpa only [ginibreFrameClosedDisjointTransferLog, Finset.sum_singleton] using
        sum_le_ginibreDisjointIntervalSumMaximum (ginibreFrameClosedIntervalTransferLog x) {s} hs
    change Real.log (ginibreMatrixTransferSize (ginibreLineIntervalProduct B s).val) ≤ _ at hLog
    rw [hI] at hLog
    have hp := Real.exp_le_exp.mpr hLog
    simpa only [Real.exp_log (ginibreMatrixTransferSize_pos P.val)] using hp

theorem ginibreFrameClosingRowWeight_transferTube (a : Fin n → ℝ) (x : X) :
    let H := ginibreScalarDiagonalIntervalSupport 1 a / 2 + ginibreFrameClosedDisjointTransferLog 1 x
    (∀ (i : J) (b c : I), ‖(ginibreFrameClosingRowWeight a x i - 1) b c‖ ≤ Real.exp H + 1) ∧
    (∀ (i : J) (b : I), -H ≤ ginibreFrameClosingRowWeightExponent a x i b) := by
  intro H
  have hD (i : J) := abs_ginibreFrameClosingRowLogDiagonal_prefix_le_support a i
  have hP (i : J) := ginibreMatrixTransferSize_closedPrefix_le_exp x i
  constructor
  · intro i b c
    let B (j : J) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x j)
    let P := (List.ofFn (ginibreFramePrefix B i)).prod
    let d := ∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j
    have hInv : ‖P.val⁻¹ b c‖ ≤ Real.exp (ginibreFrameClosedDisjointTransferLog 1 x) :=
      Matrix.norm_entry_le_entrywise_sup_norm P.val⁻¹ |>.trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (hP i))
    have hEntry : ‖ginibreFrameClosingRowWeight a x i b c‖ ≤ Real.exp H := by
      change ‖((Real.exp d : ℂ) • (P⁻¹ : Mˣ).val) b c‖ ≤ _
      rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ginibreFrameMatrixUnits_inv_val, show Real.exp H =
          Real.exp (ginibreScalarDiagonalIntervalSupport 1 a / 2) *
            Real.exp (ginibreFrameClosedDisjointTransferLog 1 x) from Real.exp_add _ _]
      exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hD i))) hInv (norm_nonneg _)
        (Real.exp_nonneg _)
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add hEntry (norm_ginibreFrameOne_entry_le _ _))
  · intro i b
    have hA : (∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j) =
        ∑ j : Fin i.val, a ⟨j.val, j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩ / 2 := by
      apply Finset.sum_congr rfl
      intro j _
      let t : Fin n := ⟨j.val, j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
      change ginibreFrameClosingRowLogDiagonal a t.castSucc = a t / 2
      unfold ginibreFrameClosingRowLogDiagonal
      rw [Fin.snoc_castSucc]
    rw [ginibreFrameClosingRowWeightExponent_eq_free, ← hA]
    have h := (abs_sub _ _).trans (add_le_add (hD i) (abs_ginibreFrameFreeDiagonalPrefix_le_transfer x b i))
    exact neg_le_of_abs_le h

end NHBandPoisson
