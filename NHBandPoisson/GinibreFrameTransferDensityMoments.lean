module

public import NHBandPoisson.GinibreFrameHierarchicalTransferMGF
public import NHBandPoisson.GinibreFrameHierarchicalDensityBound
public import NHBandPoisson.GinibreFrameJacobianTangentPowers

/-! The diagonal Jacobian is bounded by the transfer maximum for one
interval, so the hierarchical density has uniform fixed moments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "X" => (Fin n → HermitianMatrixCoordinates k)
local notation "M" => Matrix I I ℂ

theorem abs_ginibreFrameFreeDiagonalPrefix_le_transfer (x : X) (b : I) (i : J) :
    |ginibreFrameFreeDiagonalPrefix x b i|≤ginibreFrameClosedDisjointTransferLog 1 x := by
  by_cases hi : i.val=0
  · have h : ginibreFrameFreeDiagonalPrefix x b i=0 := by
      unfold ginibreFrameFreeDiagonalPrefix
      let : IsEmpty (Fin i.val) := ⟨fun t ↦ by have ht := t.isLt; omega⟩
      exact Finset.sum_of_isEmpty _
    rw [h,abs_zero]
    exact ginibreFrameClosedDisjointTransferLog_nonneg 1 x
  · let y := ginibreFrameCloseCoordinates x
    let B (t : Fin i.val) := ginibreFrameTriangularUnit (ginibreFramePrefix y i t)
    let a (t : Fin i.val) (b : I) := (ginibreFramePrefix y i t).1 b/2
    let P := (List.ofFn B).prod
    have ha : (∑ t, a t b)=ginibreFrameFreeDiagonalPrefix x b i := by
      apply Finset.sum_congr rfl
      intro t _
      let s : Fin n := ⟨t.val,t.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
      change (y s.castSucc).1 b/2=(x s).1 b/2
      simp only [y,ginibreFrameCloseCoordinates,Fin.snoc_castSucc]
    obtain ⟨hT,hD⟩ := ginibreLowerTriangular_ordered_prod B a
      (fun t ↦ ginibreFrameTriangular_lower _) (fun t j ↦ ginibreFrameTriangular_diag _ _)
    let u := ginibreFrameFreeDiagonalPrefix x b i
    have hPos : P.val b b=(Real.exp u:ℂ) := by
      have h := hD b
      rw [ha] at h
      exact h
    have hNeg : P.val⁻¹ b b=(Real.exp (-u):ℂ) := by
      have h : (P.val*P.val⁻¹) b b=1 := by
        rw [← ginibreFrameMatrixUnits_inv_val P,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_apply_eq]
      rw [ginibreLowerTriangular_mul_diag _ _ hT (Matrix.blockTriangular_inv_of_blockTriangular hT),hPos] at h
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne') (h.trans ?_)
      rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
    have hExp : Real.exp |u|≤ginibreMatrixTransferSize P.val := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
        calc
          Real.exp u = ‖P.val b b‖ := by
            rw [hPos,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
          _ ≤ ‖P.val‖ := Matrix.norm_entry_le_entrywise_sup_norm P.val
          _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
      · rw [abs_of_nonpos h]
        calc
          Real.exp (-u) = ‖P.val⁻¹ b b‖ := by
            rw [hNeg,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
          _ ≤ ‖P.val⁻¹‖ := Matrix.norm_entry_le_entrywise_sup_norm P.val⁻¹
          _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
    let s : GinibreLineInterval (n+1) := ⟨(0,i.castSucc),Nat.pos_of_ne_zero hi⟩
    have hI : ginibreLineIntervalProduct (fun t ↦ ginibreFrameTriangularUnit (y t)) s=P := by
      unfold ginibreLineIntervalProduct P
      exact congrArg (fun f ↦ (List.ofFn f).prod) (ginibreIntervalSlice_zero_eq_prefix _ i)
    have hs : ({s}:Finset (GinibreLineInterval (n+1)))∈ginibreDisjointLineIntervalFamilies (n+1) 1 :=
      mem_ginibreDisjointLineIntervalFamilies.mpr ⟨by simp,by simp⟩
    have hLog : |u|≤ginibreFrameClosedIntervalTransferLog x s := by
      unfold ginibreFrameClosedIntervalTransferLog ginibreFrameIntervalTransferLog
      rw [show ginibreLineIntervalProduct (fun t ↦ ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x t)) s=P from hI]
      exact (Real.le_log_iff_exp_le (ginibreMatrixTransferSize_pos _)).mpr hExp
    refine hLog.trans ?_
    simpa only [ginibreFrameClosedDisjointTransferLog,Finset.sum_singleton] using sum_le_ginibreDisjointIntervalSumMaximum
      (ginibreFrameClosedIntervalTransferLog x) {s} hs

theorem ginibreFrameDiagonalJacobian_pow_le_transfer (x : X) (p : ℕ) :
    ginibreFrameDiagonalJacobian x^p ≤ Real.exp
      ((4*(Fintype.card (FlagLowerEntry k):ℝ)*p)*ginibreFrameClosedDisjointTransferLog 1 x) := by
  let h := ginibreFrameClosedDisjointTransferLog 1 x
  have hD (i : J) (a : FlagLowerEntry k) : |ginibreFrameDiagonalDifference x i a|≤2*h := by
    unfold ginibreFrameDiagonalDifference
    exact (abs_sub _ _).trans ((add_le_add (abs_ginibreFrameFreeDiagonalPrefix_le_transfer x _ i)
      (abs_ginibreFrameFreeDiagonalPrefix_le_transfer x _ i)).trans_eq (by ring))
  have hLog := (ginibreFrameDiagonalJacobian_log_bounds x
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (ginibreFrameClosedDisjointTransferLog_nonneg 1 x)) hD).1
  rw [← Real.exp_log (ginibreFrameDiagonalJacobian_pos x),← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hLe := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hLog) (Nat.cast_nonneg (α:=ℝ) p)
  exact hLe.trans_eq (by ring)

theorem exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧
      ∀ {n : ℕ} {q W : ℝ} (hq : 0≤q) (hBulk : q≤1-δ) (hW : 0<W), (n+1:ℝ)/W≤H →
        let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
        (∫⁻ x, (ginibreFrameHierarchicalDensity n q W k x)^p
          ∂ginibreFrameHierarchicalLaw n q W hK k)≤C := by
  obtain ⟨A,B,hA,hB,hExp⟩ := exists_lintegral_exp_ginibreFrameHierarchicalTransfer_le hδ hδ' k
  let b := (2/min (2/3:ℝ) (2*δ))^(ginibreTriangularDimension k)
  have hb : 0≤b := by unfold b; positivity
  let t := 4*(Fintype.card (FlagLowerEntry k):ℝ)*p
  have ht : 0≤t := by unfold t; positivity
  refine ⟨ENNReal.ofReal (b^p)*ENNReal.ofReal (Real.exp (A*t*Real.sqrt H+B*t^2*H)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,?_⟩
  intro n q W hq hBulk hW hh hK
  let μ := ginibreFrameHierarchicalLaw n q W hK k
  let f (x : Fin n → HermitianMatrixCoordinates k) :=
    ENNReal.ofReal (Real.exp (t*ginibreFrameClosedDisjointTransferLog 1 x))
  have hf : Measurable f := (Real.measurable_exp.comp
    ((measurable_ginibreFrameClosedDisjointTransferLog 1).const_mul t)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (b^p)*f x ∂μ := by
      apply lintegral_mono
      intro x
      have hj := ENNReal.ofReal_le_ofReal (ginibreFrameDiagonalJacobian_pow_le_transfer x p)
      have h := pow_le_pow_left' (ginibreFrameHierarchicalDensity_le_diagonalJacobian hq hδ hBulk hW k n x) p
      change _≤(ENNReal.ofReal (b*ginibreFrameDiagonalJacobian x))^p at h
      rw [← ENNReal.ofReal_pow (mul_nonneg hb (ginibreFrameDiagonalJacobian_pos x).le),
        mul_pow,ENNReal.ofReal_mul (pow_nonneg hb _)] at h
      exact h.trans (mul_le_mul' le_rfl hj)
    _ = ENNReal.ofReal (b^p)*(∫⁻ x, f x ∂μ) := lintegral_const_mul _ hf
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      refine (hExp hq hBulk hW 1 ht).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      simp only [Nat.cast_one,mul_one]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (mul_nonneg hA.le ht))
        (mul_le_mul_of_nonneg_left hh (mul_nonneg hB.le (sq_nonneg _)))

theorem exists_lintegral_pow_ginibreFrameHierarchicalDensity_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧
      ∀ {n : ℕ} {q W : ℝ} (hq : 0≤q) (hBulk : q≤1-δ) (hW : 0<W), (n+1:ℝ)/W≤1 →
        let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
        (∫⁻ x, (ginibreFrameHierarchicalDensity n q W k x)^p
          ∂ginibreFrameHierarchicalLaw n q W hK k)≤C :=
  exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le hδ hδ' k p

end NHBandPoisson
