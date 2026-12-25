module

public import NHBandPoisson.OpenSmallBondNegativeLog
public import NHBandPoisson.OpenSmallPowerGapBounds
public import NHBandPoisson.SmallPowerContraction

/-! A fixed gap length contracts at some small power at each
deterministic spectral point. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem openSmallPowerGapBase_pos (hW : 0<W) : 0<openSmallPowerGapBase W := by
  have hS : (0 : ℝ)<W := by exact_mod_cast hW
  have hB : 0<gaussianDiagonalInverseBound W W (3/4) := by
    unfold gaussianDiagonalInverseBound
    exact bot_lt_iff_ne_bot.mpr (mul_ne_zero (by exact_mod_cast hW.ne')
      (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hJ : 0 < ENNReal.ofReal (2 * (W : ℝ)) := ENNReal.ofReal_pos.mpr (by positivity)
  unfold openSmallPowerGapBase
  exact ENNReal.rpow_pos_of_nonneg
    (bot_lt_iff_ne_bot.mpr (mul_ne_zero hB.ne' (pow_ne_zero 2 hJ.ne'))) (by norm_num)

theorem openSmallPowerGapBase_lt_top (W : ℕ) : openSmallPowerGapBase W<⊤ := by
  have hB : gaussianDiagonalInverseBound W W (3/4)<⊤ :=
    ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  unfold openSmallPowerGapBase
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_lt_top hB (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne

noncomputable def openEndpointSquareMass (z : ℂ) (A : BandMatrix W (n+1)) : ℝ :=
  matrixSquareMass (extractBlock (shiftedBandMatrix A z)⁻¹ 0 (Fin.last n))

theorem measurable_openEndpointSquareMass (W n : ℕ) (z : ℂ) :
    Measurable (openEndpointSquareMass (W := W) (n := n) z) :=
  measurable_matrixSquareMass.comp ((measurable_extractBlock W 0 (Fin.last n)).comp
    (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable))

theorem ae_openEndpointSquareMass_pos (hW : 0<W) (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw W (n+1), 0<openEndpointSquareMass z A := by
  let j : Fin W := ⟨0,hW⟩
  filter_upwards [ae_openResolventEntry_ne_zero hW z ((0 : Fin (n+1)),j) (Fin.last n,j)] with A hA
  have h := norm_sq_le_matrixSquareMass (extractBlock (shiftedBandMatrix A z)⁻¹ 0 (Fin.last n)) j j
  exact (sq_pos_of_pos (norm_pos_iff.mpr hA)).trans_le h

theorem openEndpointMoment_eq_squareMass (W n : ℕ) (z : ℂ) (p : ℝ) :
    openEndpointMoment W (n+1) (by omega) z p =
      ∫⁻ A, ENNReal.ofReal ((openEndpointSquareMass z A)^p) ∂openMatrixLaw W (n+1) := by
  rfl

noncomputable def openGapScaledLog (z : ℂ) (A : BandMatrix W (n+1)) : ℝ :=
  Real.log (openSmallPowerGapBase W).toReal+2*openEndpointLog z A

theorem measurable_openGapScaledLog (W n : ℕ) (z : ℂ) :
    Measurable (openGapScaledLog (W := W) (n := n) z) := by
  have h : Measurable (openEndpointLog (W := W) (n := n) z) := Real.measurable_log.comp
    (Real.continuous_sqrt.measurable.comp (measurable_openEndpointSquareMass W n z))
  exact (h.const_mul 2).const_add _

theorem lintegral_exp_openGapScaledLog (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) :
    (∫⁻ A, ENNReal.ofReal (Real.exp (p*openGapScaledLog z A)) ∂openMatrixLaw W (n+1)) =
      (openSmallPowerGapBase W)^p*openEndpointMoment W (n+1) (by omega) z p := by
  let B := (openSmallPowerGapBase W).toReal
  have hB : 0<B := ENNReal.toReal_pos (openSmallPowerGapBase_pos hW).ne'
    (openSmallPowerGapBase_lt_top W).ne
  have hBE : ENNReal.ofReal B=openSmallPowerGapBase W := ENNReal.ofReal_toReal (openSmallPowerGapBase_lt_top W).ne
  rw [openEndpointMoment_eq_squareMass]
  have hf : Measurable (fun A : BandMatrix W (n+1) ↦ ENNReal.ofReal ((openEndpointSquareMass z A)^p)) :=
    ENNReal.measurable_ofReal.comp ((measurable_realRpow_const p).comp (measurable_openEndpointSquareMass W n z))
  rw [← lintegral_const_mul _ hf]
  apply lintegral_congr_ae
  filter_upwards [ae_openEndpointSquareMass_pos (n := n) hW z] with A hA
  let m := openEndpointSquareMass z A
  have hLog : openEndpointLog z A=Real.log m/2 := Real.log_sqrt hA.le
  have hX : openGapScaledLog z A=Real.log B+Real.log m := by
    change Real.log B+2*openEndpointLog z A=_
    rw [hLog]
    ring
  have hExp : Real.exp (p*openGapScaledLog z A)=B^p*m^p := by
    rw [hX,mul_add,Real.exp_add,Real.rpow_def_of_pos hB,Real.rpow_def_of_pos hA]
    congr 2 <;> ring
  rw [hExp,ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_rpow_of_nonneg hB.le hp.le,hBE]

theorem integrable_exp_openGapScaledLog (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    Integrable (fun A : BandMatrix W (n+1) ↦ Real.exp (p*openGapScaledLog z A)) (openMatrixLaw W (n+1)) := by
  let H (A : BandMatrix W (n+1)) := Real.exp (p*openGapScaledLog z A)
  have hH : Measurable H := Real.measurable_exp.comp ((measurable_openGapScaledLog W n z).const_mul p)
  refine ⟨hH.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ A, ENNReal.ofReal ‖H A‖ ∂openMatrixLaw W (n+1))<⊤
  have hNorm (A : BandMatrix W (n+1)) : ‖H A‖ = H A := Real.norm_of_nonneg (Real.exp_nonneg _)
  simp_rw [hNorm]
  change (∫⁻ A, ENNReal.ofReal (Real.exp (p*openGapScaledLog z A)) ∂openMatrixLaw W (n+1))<⊤
  rw [lintegral_exp_openGapScaledLog hW z hp]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le (openSmallPowerGapBase_lt_top W).ne)
    (openEndpointMoment_lt_top hW z hp hp' n)

/-- A single gap length works for all spectral points. The positive
contracting power in this lemma can still depend on the spectral point. -/
theorem exists_openGap_pointwise_contraction (hW : 0<W) :
    ∃ n : ℕ, 3≤n ∧ ∀ z : ℂ, ∃ p : ℝ, 0<p ∧ p≤3/8 ∧
      (openSmallPowerGapBase W)^p*openEndpointMoment W (n+1) (by omega) z p<1 := by
  let B := (openSmallPowerGapBase W).toReal
  let D := |Real.log B|+1
  have hD : 0≤D := by unfold D; positivity
  obtain ⟨n,hn,hN⟩ := exists_openEndpointLog_mean_le hW D hD
  refine ⟨n,hn,?_⟩
  intro z
  let μ := openMatrixLaw W (n+1)
  have hI : Integrable (openEndpointLog (W := W) (n := n) z) μ := by
    simpa only [Measure.restrict_univ] using
      (openBondEvent_endpointLog_le hW (by omega) z Set.univ (isOpenBondEvent_univ W n) ⟨0,hW⟩).1
  let S := openGapScaledLog (W := W) (n := n) z
  have hS : Integrable S μ := (integrable_const (Real.log B)).add (hI.const_mul 2)
  have hNeg : (∫ A, S A ∂μ)<0 := by
    change (∫ A, Real.log B+2*openEndpointLog z A ∂μ)<0
    rw [integral_add (integrable_const (Real.log B)) (hI.const_mul 2),integral_const_mul,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    have h := hN z
    unfold D at h
    linarith [le_abs_self (Real.log B),abs_nonneg (Real.log B)]
  obtain ⟨p,hp,hp',h⟩ := exists_smallPower_exponentialMean_lt_one μ S
    (measurable_openGapScaledLog W n z) hS (by norm_num : (0:ℝ)<3/4)
    (integrable_exp_openGapScaledLog hW z (by norm_num) (by norm_num)) hNeg
  refine ⟨p,hp,by linarith,?_⟩
  have hExp := integrable_exp_openGapScaledLog (n := n) hW z hp (by linarith)
  have hE := ofReal_integral_eq_lintegral_ofReal hExp
    (Filter.Eventually.of_forall fun A ↦ Real.exp_nonneg (p*S A))
  rw [lintegral_exp_openGapScaledLog hW z hp] at hE
  rw [← hE]
  simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr h

end NHBandPoisson
