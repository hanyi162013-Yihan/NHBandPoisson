module

public import NHBandPoisson.GinibreFramePrefixRecursion
public import NHBandPoisson.GinibreFrameClosingMeasurable

/-! Bounding a triangular row and its inverse in the entrywise norm
gives the logarithmic transfer estimate used in rank induction. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "J" => I ⊕ Fin 1
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "V" => I → ℂ

def ginibreMatrixTransferSize {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℂ) : ℝ :=
  max 1 (max ‖A‖ ‖A⁻¹‖)

theorem one_le_ginibreMatrixTransferSize {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℂ) : 1≤ginibreMatrixTransferSize A := le_max_left _ _

theorem ginibreMatrixTransferSize_pos {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℂ) : 0<ginibreMatrixTransferSize A :=
  zero_lt_one.trans_le (one_le_ginibreMatrixTransferSize A)

private theorem norm_vecMul_entry_le (u : V) (B : M) (i : I) :
    ‖(u ᵥ* B) i‖≤(k:ℝ)*‖u‖*‖B‖ := by
  change ‖∑ a, u a*B a i‖≤_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ : I ↦ ‖u‖*‖B‖) fun a _ ↦ ?_).trans_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm u a) (Matrix.norm_entry_le_entrywise_sup_norm B)
      (norm_nonneg _) (norm_nonneg _)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem ginibreFrameRow_transferSize_le (B : U) (d : ℝ) (u : V) :
    ginibreMatrixTransferSize (ginibreFrameRow B d u)≤
      ginibreMatrixTransferSize B.val*Real.exp |d| *(1+(k+1:ℝ)*‖u‖) := by
  let A := ginibreMatrixTransferSize B.val
  let D := Real.exp |d|
  let U₀ := (k+1:ℝ)*‖u‖
  let T := A*D*(1+U₀)
  have hA : 1≤A := one_le_ginibreMatrixTransferSize B.val
  have hA' : 0≤A := zero_le_one.trans hA
  have hD : 1≤D := Real.one_le_exp_iff.mpr (abs_nonneg d)
  have hD' : 0≤D := zero_le_one.trans hD
  have hU : 0≤U₀ := by unfold U₀; positivity
  have hT : 1≤T := by
    have h := mul_le_mul hA hD zero_le_one hA'
    rw [one_mul] at h
    have h' := mul_le_mul h (show 1≤1+U₀ by linarith) zero_le_one (mul_nonneg hA' hD')
    simpa only [one_mul] using h'
  have h₁ : A≤T := by
    have h := mul_le_mul_of_nonneg_left hD hA'
    rw [mul_one] at h
    have h' := mul_le_mul_of_nonneg_left (show 1≤1+U₀ by linarith) (mul_nonneg hA' hD')
    rw [mul_one] at h'
    exact h.trans h'
  have h₂ : D≤T := by
    have h := mul_le_mul_of_nonneg_right hA hD'
    have h' := mul_le_mul_of_nonneg_left (show 1≤1+U₀ by linarith) (mul_nonneg hA' hD')
    rw [one_mul] at h
    rw [mul_one] at h'
    exact h.trans h'
  have h₃ : ‖u‖*D≤T := by
    have hu : ‖u‖≤U₀ := by
      unfold U₀
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1:ℝ)≤(k+1:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k]) (norm_nonneg u)
    have hp := mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_left zero_le_one)) hD'
    refine hp.trans ?_
    unfold T
    have hh := mul_le_mul_of_nonneg_right hA (show 0≤D*(1+U₀) by positivity)
    rw [one_mul,← mul_assoc,mul_comm D (1+U₀)] at hh
    exact hh
  have h₄ : (k:ℝ)*‖u‖*A≤T := by
    have hu : (k:ℝ)*‖u‖≤1+U₀ := by
      unfold U₀
      nlinarith only [norm_nonneg u]
    have h := mul_le_mul_of_nonneg_right hu hA'
    have hE := mul_le_mul_of_nonneg_right hD (show 0≤A*(1+U₀) by positivity)
    unfold T
    nlinarith only [h,hE]
  have hB : ‖B.val‖≤A := (le_max_left _ _).trans (le_max_right _ _)
  have hInv : ‖(B⁻¹:U).val‖≤A := by
    rw [ginibreFrameMatrixUnits_inv_val]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hExp : ‖(Real.exp d:ℂ)‖≤D := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hExp' : ‖(Real.exp (-d):ℂ)‖≤D := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have hMatrix : ‖ginibreFrameRow B d u‖≤T := by
    apply (Matrix.norm_le_iff (zero_le_one.trans hT)).mpr
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact (Matrix.norm_entry_le_entrywise_sup_norm B.val).trans (hB.trans h₁)
    · exact (show ‖(0:ℂ)‖≤T by simpa using zero_le_one.trans hT)
    · exact (norm_vecMul_entry_le u B.val j).trans
        ((mul_le_mul_of_nonneg_left hB (by positivity)).trans h₄)
    · have hj : i=j := Subsingleton.elim _ _
      subst j
      simpa only [ginibreFrameRow,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one] using hExp.trans h₂
  have hMatrixInv : ‖(ginibreFrameRow B d u)⁻¹‖≤T := by
    rw [ginibreFrameRow_inverse]
    apply (Matrix.norm_le_iff (zero_le_one.trans hT)).mpr
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact (Matrix.norm_entry_le_entrywise_sup_norm (B⁻¹:U).val).trans (hInv.trans h₁)
    · exact (show ‖(0:ℂ)‖≤T by simpa using zero_le_one.trans hT)
    · have he : (-((Real.exp (-d):ℂ) • (u ᵥ* B.val))) ᵥ* (B⁻¹:U).val =
          -((Real.exp (-d):ℂ) • u) := by
        rw [neg_vecMul,smul_vecMul,vecMul_vecMul,Units.mul_inv,vecMul_one]
      change ‖((-((Real.exp (-d):ℂ) • (u ᵥ* B.val))) ᵥ* (B⁻¹:U).val) j‖≤T
      rw [he,Pi.neg_apply,norm_neg,Pi.smul_apply,smul_eq_mul,norm_mul]
      exact (mul_le_mul hExp' (norm_le_pi_norm u j) (norm_nonneg _) hD').trans
        ((mul_comm D ‖u‖).le.trans h₃)
    · have hj : i=j := Subsingleton.elim _ _
      subst j
      simpa only [ginibreFrameRow,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one] using hExp'.trans h₂
  exact max_le hT (max_le hMatrix hMatrixInv)

theorem ginibreFrameRow_log_transferSize_le (B : U) (d : ℝ) (u : V) :
    Real.log (ginibreMatrixTransferSize (ginibreFrameRow B d u))≤
      Real.log (ginibreMatrixTransferSize B.val)+|d|+(k+1:ℝ)*‖u‖ := by
  have hA := ginibreMatrixTransferSize_pos B.val
  have hU : 0<(1+(k+1:ℝ)*‖u‖) := by positivity
  have h := Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (ginibreMatrixTransferSize_pos _)) (Set.mem_Ioi.mpr (by positivity))
    (ginibreFrameRow_transferSize_le B d u)
  rw [Real.log_mul (mul_ne_zero hA.ne' (Real.exp_pos _).ne') hU.ne',
    Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  refine h.trans (add_le_add le_rfl ?_)
  linarith only [Real.log_le_sub_one_of_pos hU]

theorem ginibreFrameRow_log_transferSize_weighted_le (B : U) (d : ℝ) (u : V)
    {D P S C : ℝ} (hD : 0≤D) (hP : 0≤P) (hS : 0≤S) (hC : 0≤C)
    (hd : |d|≤D) (hu : ‖u‖≤C*S*Real.exp (D+P)) :
    Real.log (ginibreMatrixTransferSize (ginibreFrameRow B d u))≤
      Real.log (ginibreMatrixTransferSize B.val)+2*D+P+(k+1:ℝ)*C*S := by
  let b := (k+1:ℝ)*C*S
  have hb : 0≤b := by unfold b; positivity
  have hI : 1≤Real.exp (D+P) := Real.one_le_exp_iff.mpr (add_nonneg hD hP)
  have hu' : (k+1:ℝ)*‖u‖≤b*Real.exp (D+P) := by
    have h := mul_le_mul_of_nonneg_left hu (show 0≤(k+1:ℝ) by positivity)
    exact h.trans_eq (by unfold b; ring)
  have hF : 1+(k+1:ℝ)*‖u‖≤Real.exp (D+P)*Real.exp b := calc
    _ ≤ Real.exp (D+P)+b*Real.exp (D+P) := add_le_add hI hu'
    _ = Real.exp (D+P)*(1+b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp b]) (Real.exp_nonneg _)
  have hSize := ginibreFrameRow_transferSize_le B d u
  refine (Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (ginibreMatrixTransferSize_pos _))
    (Set.mem_Ioi.mpr (mul_pos (mul_pos (ginibreMatrixTransferSize_pos _) (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (Real.exp_pos _))))
    (hSize.trans (mul_le_mul_of_nonneg_left hF
      (mul_nonneg (ginibreMatrixTransferSize_pos _).le (Real.exp_nonneg _))))).trans ?_
  rw [Real.log_mul (mul_ne_zero (ginibreMatrixTransferSize_pos _).ne' (Real.exp_pos _).ne')
    (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'),
    Real.log_mul (ginibreMatrixTransferSize_pos _).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,Real.log_exp]
  unfold b
  linarith only [hd]

end NHBandPoisson
