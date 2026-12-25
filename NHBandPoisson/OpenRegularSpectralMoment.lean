module

public import NHBandPoisson.OpenJointGaussianReference
public import NHBandPoisson.OpenJointRealizedLineTest
public import NHBandPoisson.BoxMarkedRadialMass

/-! The regular-profile second inverse mark is bounded by the ordinary
marked spectral intensity. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W L : ℕ}

set_option maxHeartbeats 2900000 in
theorem exists_lintegral_openRegularSpectral_inverse_le_marked {c : ℝ} (hc : 0<c) (hc' : c≤1) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧ ∀ n W : ℕ, 4/c≤(W+2:ℝ) →
    ∀ F : ℂ → ℝ≥0∞, Measurable F → (∀ z,1<‖z‖ → F z=0) →
      (∫⁻ A,∑ j,
        (boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j))⁻¹*
          (openRegularRightTest W n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j))
        ∂openMatrixLaw (W+2) (n+1))≤
      K*(∫⁻ A,∑ j, boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j)*
          (openRegularRightTest W n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j))
        ∂openMatrixLaw (W+2) (n+1)) := by
  obtain ⟨K,hK,h⟩ := exists_openJointRegularReference_inverseMark_le hc hc'
  refine ⟨K,hK,?_⟩
  intro n W hWidth F hF hSupport
  let k := OpenJointScalarCount (W+2) (n+1)
  let hW : 0<W+2 := by omega
  let hL := Nat.succ_pos n
  let S := openJointScalarSupport hW hL
  let hS := openJointScalarSupport_pivots hW hL
  let μ := (jointReferenceGaussian k).prod (jointReferenceGaussian k)
  let d := gaussianProjectiveChartConstant k
  let C := jointGaussianFibreConstant (W+2) S
  let Z (p : ℂ × JointLinePair k) : ℂ × JointLinePair k :=
    (p.1,normalizedGaussianDirection p.2.1,normalizedGaussianDirection p.2.2)
  have hZ : Measurable Z := measurable_fst.prodMk
    ((measurable_normalizedGaussianDirection.comp measurable_snd.fst).prodMk
      (measurable_normalizedGaussianDirection.comp measurable_snd.snd))
  let J (p : ℂ × JointLinePair k) :=
    jointSpectralFibreWeight (W+2) S hS p.1 p.2.1 p.2.2
  have hJ : Measurable J := measurable_jointSpectralFibreWeight (W+2) S hS
  let Γ (p : ℂ × JointLinePair k) := jointProjectiveLineMark (W+2) S p.2.1 p.2.2
  let R (p : ℂ × JointLinePair k) := pathPhaseRegularProfileIndicator c p.1 (openJointRightProfile hW p.2.2)
  have hΓ : Measurable Γ := (measurable_jointProjectiveLineMark (W+2) S).comp measurable_snd
  have hR : Measurable R := by
    let r (p : ℂ × JointLinePair k) := (p.1,openJointRightProfile hW p.2.2)
    have hr : Measurable r := measurable_fst.prodMk ((measurable_openJointRightProfile hW).comp measurable_snd.snd)
    exact (measurable_pathPhaseRegularProfileIndicator c).comp hr
  let h₁ (p : ℂ × JointLinePair k) := J (Z p)*Γ (Z p)*R (Z p)
  let h₂ (p : ℂ × JointLinePair k) := J (Z p)*(Γ (Z p))⁻¹*R (Z p)
  have h₁M : Measurable h₁ := (((hJ.comp hZ).mul (hΓ.comp hZ)).mul (hR.comp hZ))
  have h₂M : Measurable h₂ := (((hJ.comp hZ).mul (hΓ.comp hZ).inv).mul (hR.comp hZ))
  have hRep (g : ℝ≥0∞ → ℝ≥0∞) (hg : Measurable g) :
      d^2*(∫⁻ A,∑ j,g (boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j))*
        (openRegularRightTest W n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j))
          ∂openMatrixLaw (W+2) (n+1))=
        C*∫⁻ z,∫⁻ p,J (Z (z,p))*g (Γ (Z (z,p)))*(R (Z (z,p))*F z) ∂μ := by
    let H := openJointMarkedLineTest (n:=n) hW c g F
    have hH : Measurable H := measurable_openJointMarkedLineTest hW c hg hF
    have h₀ := lintegral_openJointGaussian_referenceLineTest hW hL H hH
      (openJointMarkedLineTest_phase hW c g F)
    change d^2*(∑ j : JointSpectralLabel k,∫⁻ x,
        jointChartUnitLineTest S hS (openJointMarkedLineTest (n:=n) hW c g F)
          (jointSquareBranchInverse S j (openJointScalarEntries hW hL x)) ∂openSampleLaw (W+2) (n+1)) =
      C*(∫⁻ z,∫⁻ p,J (Z (z,p))*(g (Γ (Z (z,p)))*(R (Z (z,p))*F z)) ∂μ) at h₀
    rw [lintegral_openJointMarkedLineTest_eq_spectralSum (n:=n) hW c hg hF] at h₀
    simpa only [mul_assoc] using h₀
  have hSlice (z : ℂ) :
     (∫⁻ p,h₂ (z,p)*F z ∂μ)≤K*(∫⁻ p,h₁ (z,p)*F z ∂μ) := by
    by_cases hz : ‖z‖≤1
    · have h₁z : Measurable (fun p : JointLinePair k ↦ h₁ (z,p)) := h₁M.comp (measurable_const.prodMk measurable_id)
      have h₂z : Measurable (fun p : JointLinePair k ↦ h₂ (z,p)) := h₂M.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const _ h₁z,lintegral_mul_const _ h₂z,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h n W hWidth z hz) zero_le
    · simp [hSupport z (lt_of_not_ge hz)]
  have hM : Measurable (fun z ↦ ∫⁻ p,h₁ (z,p)*F z ∂μ) :=
    (h₁M.mul (hF.comp measurable_fst)).lintegral_prod_right'
  have hOuter : (∫⁻ z,∫⁻ p,h₂ (z,p)*F z ∂μ)≤K*(∫⁻ z,∫⁻ p,h₁ (z,p)*F z ∂μ) := by
    rw [← lintegral_const_mul _ hM]
    exact lintegral_mono hSlice
  have hd₀ : d^2≠0 := pow_ne_zero _ (gaussianProjectiveChartConstant_ne_zero _)
  have hd₁ : d^2≠∞ := ENNReal.pow_ne_top (gaussianProjectiveChartConstant_ne_top _)
  apply (ENNReal.mul_le_mul_iff_right hd₀ hd₁).mp
  have hLHS := hRep Inv.inv measurable_id.inv
  have hRHS := hRep id measurable_id
  simp only [id_eq] at hRHS
  rw [mul_left_comm (d^2) K,hLHS,hRHS]
  change C*(∫⁻ z,∫⁻ p,J (Z (z,p))*(Γ (Z (z,p)))⁻¹*(R (Z (z,p))*F z) ∂μ)≤
    K*(C*(∫⁻ z,∫⁻ p,J (Z (z,p))*Γ (Z (z,p))*(R (Z (z,p))*F z) ∂μ))
  have hm₁ (z : ℂ) (p : JointLinePair k) :
      J (Z (z,p))*Γ (Z (z,p))*(R (Z (z,p))*F z)=h₁ (z,p)*F z := (mul_assoc _ _ _).symm
  have hm₂ (z : ℂ) (p : JointLinePair k) :
      J (Z (z,p))*(Γ (Z (z,p)))⁻¹*(R (Z (z,p))*F z)=h₂ (z,p)*F z := (mul_assoc _ _ _).symm
  simp_rw [hm₁,hm₂]
  rw [mul_left_comm K C]
  exact mul_le_mul_of_nonneg_left hOuter zero_le

theorem boxMarkedSpectralSum_eq_totalMark (R : Fin L → Fin L → Prop) [DecidableRel R]
    (H : ℂ × BandMatrix W L → ℝ≥0∞) (A : BandMatrix W L) :
    boxMarkedSpectralSum (fun p ↦ R p.1.1 p.2.1) H A=
      (((W*L:ℕ):ℝ≥0∞)⁻¹)*∑ j,boxTotalSpectralMark R A (orderedEigenvalues A j)*
        H (orderedEigenvalues A j,A) := by
  unfold boxMarkedSpectralSum boxRowMarkedSpectralSum boxTotalSpectralMark
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

theorem boxMarkedDensity_one_le (P : BoxEntrySupport W L) [DecidablePred P]
    (hW : 0<W) (hL : 0<L) (z : ℂ) :
    boxMarkedDensity P (fun _ ↦ 1) z≤ENNReal.ofReal (1/Real.pi) := by
  have hRow (i : Site W L) : boxRowMarkedDensity P i (fun _ ↦ 1) z≤ENNReal.ofReal (1/Real.pi) := by
    unfold boxRowMarkedDensity gaussianRowMarkedIntensity
    simp only [lintegral_const,measure_univ,mul_one]
    refine (lintegral_mono (g:=fun _ ↦ ENNReal.ofReal (1/Real.pi)) fun x ↦ ?_).trans_eq (by
      rw [lintegral_const,measure_univ,mul_one])
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by
      unfold gaussianRowSpectralVariance
      positivity))
  unfold boxMarkedDensity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hRow i)) zero_le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_site,nsmul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top _),
    one_mul]
  norm_cast
  exact (Nat.mul_pos hW hL).ne'

end NHBandPoisson
