module

public import NHBandPoisson.OpenRightSpectralColumn
public import NHBandPoisson.OpenRightInvariantJacobian
public import NHBandPoisson.OpenKernelAlignedEnergy
public import NHBandPoisson.OneColumnCauchyBinet

/-! The upper comparison of Appendix C on an ordinary path follows from
the spectral-column expansion and its nonnegative cofactor sum. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openRightCofactorSquaredMean (z : ℂ) (v : BandVector W (n+1))
    (i r : Site W (n+1)) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (‖(openKernelFullResidual v (shiftedBandMatrix A z)).adjugate i r‖^2)
    ∂openMatrixLaw W (n+1)

noncomputable def openRightComparisonJacobian (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((μ (Fin.last n))⁻¹)*
    ∑ b, ENNReal.ofReal (μ b)*openRightCofactorSquaredMean z (alignedVector a μ) (Fin.last n,a) (b,a)

theorem norm_charpolyCoeff_sq_le_openRightCofactorSum (Y : BandMatrix W (n+1)) (a : Fin W)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) (hY : Y *ᵥ alignedVector a μ=0) :
    ‖Y.charpoly.coeff 1‖^2≤(n+1:ℝ)*(μ (Fin.last n))⁻¹*
      ∑ b, μ b*‖Y.adjugate (Fin.last n,a) (b,a)‖^2 := by
  let i : Site W (n+1) := (Fin.last n,a)
  let v := alignedVector a μ
  let F (b : Fin (n+1)) := (Real.sqrt (μ b):ℂ)*Y.adjugate i (b,a)
  have hVi : ‖v i‖^2=μ (Fin.last n) := by
    simp [v,i,alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hμ _).le]
  have hNonzero : v i≠0 := by
    intro h
    simp [h] at hVi
    exact (ne_of_gt (hμ _)) hVi.symm
  have hEq : (Y.updateCol i v).det=∑ b,F b := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single a]
    · have h : v (b,a)=(Real.sqrt (μ b):ℂ) := by simp [v,alignedVector]
      rw [h]
      exact mul_comm _ _
    · intro j _ hj
      simp [v,alignedVector,hj]
    · simp
  have hF (b : Fin (n+1)) : ‖F b‖^2=μ b*‖Y.adjugate i (b,a)‖^2 := by
    unfold F
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hμ b).le]
  have h := norm_sum_sq_le_card_mul_sum_norm_sq F
  rw [Fintype.card_fin,← hEq,norm_det_updateCol_kernel_eq Y i v hNonzero hY,mul_pow,hVi] at h
  simp_rw [hF] at h
  have hPos := hμ (Fin.last n)
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hPos.le)
  rw [← mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul] at hh
  push_cast at hh
  refine hh.trans_eq ?_
  ring

theorem expectedOpenInvariantJacobian_le_openRightComparisonJacobian (a : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) :
    expectedOpenInvariantJacobian z (alignedVector a μ)≤
      ((n+1:ℕ):ℝ≥0∞)*openRightComparisonJacobian a z μ := by
  let v := alignedVector a μ
  let i : Site W (n+1) := (Fin.last n,a)
  let Y (A : BandMatrix W (n+1)) := openKernelFullResidual v (shiftedBandMatrix A z)
  let F (b : Fin (n+1)) (A : BandMatrix W (n+1)) := ENNReal.ofReal (‖(Y A).adjugate i (b,a)‖^2)
  let g (A : BandMatrix W (n+1)) := ∑ b, ENNReal.ofReal (μ b)*F b A
  let C : ℝ≥0∞ := ((n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (μ (Fin.last n))⁻¹
  have hF (b : Fin (n+1)) : Measurable (F b) := ENNReal.measurable_ofReal.comp
    (((continuous_adjugate_apply i (b,a)).comp ((continuous_openKernelFullResidual v).comp
      (continuous_shiftedBandMatrix z))).norm.pow 2).measurable
  have hg : Measurable g := Finset.measurable_fun_sum _ fun b _ ↦ measurable_const.mul (hF b)
  have hY := ae_openKernelFullResidual_mulVec_eq_zero z v
    (fun b ↦ by rw [show v=alignedVector a μ from rfl,blockMass_alignedVector a μ b (hμ b).le]; exact hμ b)
  have hp : ∀ᵐ A ∂openMatrixLaw W (n+1), ENNReal.ofReal (‖(Y A).charpoly.coeff 1‖^2)≤C*g A := by
    filter_upwards [hY] with A hA
    apply (ENNReal.ofReal_le_ofReal (norm_charpolyCoeff_sq_le_openRightCofactorSum (Y A) a μ hμ hA)).trans_eq
    have hn : 0≤(n+1:ℝ) := by positivity
    have hi : 0≤(μ (Fin.last n))⁻¹ := inv_nonneg.mpr (hμ _).le
    rw [ENNReal.ofReal_mul (mul_nonneg hn hi),ENNReal.ofReal_mul hn,
      ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ mul_nonneg (hμ b).le (sq_nonneg _))]
    simp_rw [ENNReal.ofReal_mul (hμ _).le]
    have hNat : ENNReal.ofReal (n+1:ℝ)=((n+1:ℕ):ℝ≥0∞) := by
      simpa only [Nat.cast_add,Nat.cast_one] using (ENNReal.ofReal_natCast (n+1))
    simp only [hNat,C,g,F,i]
  unfold expectedOpenInvariantJacobian
  refine (lintegral_mono_ae hp).trans_eq ?_
  rw [lintegral_const_mul C hg]
  unfold g openRightComparisonJacobian openRightCofactorSquaredMean C
  have hTerm (b : Fin (n+1)) : Measurable (fun A ↦ ENNReal.ofReal (μ b)*F b A) :=
    measurable_const.mul (hF b)
  rw [lintegral_finsetSum _ (fun b _ ↦ hTerm b)]
  simp_rw [lintegral_const_mul _ (hF _),mul_assoc]
  rfl

end NHBandPoisson
