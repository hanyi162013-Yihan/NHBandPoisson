module

public import NHBandPoisson.OpenCofactorNormalization
public import NHBandPoisson.OpenRightCofactorLower

/-! The actual comparison cofactor sum has uniform relative slopes
in the right profile increments. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openRightComparisonReference (a : Fin W) (z : ℂ) (y : Fin n → ℝ) : ℝ :=
  ∑ b : Fin (n+1), ∑ rows : Finset (KernelRetainedSites a n),
    if h : rows.card=(openCofactorAmplitudeColumns a n).card then
      ∑ κ, openCofactorOrientationCoefficient a (b,a) z rows h κ *
        openRightReferenceTerm y b (‖z‖^2) (kernelOrientationSlots κ) (openCofactorReferenceBeta a (b,a) rows)
    else 0

theorem openRightComparisonReference_nonneg (a : Fin W) (z : ℂ) (y : Fin n → ℝ) :
    0≤openRightComparisonReference a z y := by
  unfold openRightComparisonReference
  exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun rows _ ↦ by
    split
    · exact Finset.sum_nonneg fun κ _ ↦ mul_nonneg (openCofactorOrientationCoefficient_nonneg a (b,a) z rows _ κ)
        (openRightReferenceTerm_pos y b (sq_nonneg _) (center_notMem_kernelOrientationSlots κ)
          (openCofactorReferenceBeta_nonneg a (b,a) rows)).le
    · exact le_rfl

theorem openRightComparisonReference_le (a : Fin W) (z : ℂ) (x y : Fin n → ℝ) :
    openRightComparisonReference a z x≤Real.exp (18*∑ e,|x e-y e|)*openRightComparisonReference a z y := by
  let C := Real.exp (18*∑ e,|x e-y e|)
  unfold openRightComparisonReference
  change _≤C*_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro rows _
  split
  · rename_i h
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro κ _
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left
      (openRightReferenceTerm_le x y b (sq_nonneg _) (center_notMem_kernelOrientationSlots κ)
        (openCofactorReferenceBeta_nonneg a (b,a) rows)) (openCofactorOrientationCoefficient_nonneg a (b,a) z rows h κ)
  · rename_i h
    simp [h]

noncomputable def openRightStandardization (a : Fin W) (n : ℕ) : ℝ :=
  (3*W:ℝ)^Fintype.card (DeletedSite ((Fin.last n,a) : Site W (n+1)))

theorem openRightStandardization_pos (hW : 0<W) (a : Fin W) (n : ℕ) :
    0<openRightStandardization a n := by unfold openRightStandardization; positivity

set_option maxHeartbeats 1700000 in
theorem openRightComparisonJacobian_eq_reference (hW : 0<W) (a : Fin W) (z : ℂ) (y : Fin n → ℝ) :
    openRightComparisonJacobian a z (pinnedProfileMass (openPathCumulativeLog y))=
      ENNReal.ofReal (openRightComparisonReference a z y/openRightStandardization a n) := by
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let S := openRightStandardization a n
  let P := ∏ e : Fin n, μ e.castSucc
  let B := kernelPathBondMassProduct μ
  let Q (b : Fin (n+1)) := ∑ rows : Finset (KernelRetainedSites a n),
    if h : rows.card=(openCofactorAmplitudeColumns a n).card then
      ∑ κ, openCofactorOrientationCoefficient a (b,a) z rows h κ *
        openCofactorBareReferenceTerm a (b,a) z rows κ y
    else 0
  let U (b : Fin (n+1)) := Real.exp (openPathPrefixLog y b-(∑ e,y e)/2)
  have hμ (b : Fin (n+1)) : 0<μ b := by unfold μ; exact pinnedProfileMass_pos _ _
  have hP : 0<P := Finset.prod_pos fun e _ ↦ hμ e.castSucc
  have hS : 0<S := openRightStandardization_pos hW a n
  have hB : 0<B := by
    unfold B kernelPathBondMassProduct
    exact Finset.prod_pos fun e _ ↦ Real.sqrt_pos.mpr (mul_pos (hμ e.castSucc) (hμ e.succ))
  have hQ (b : Fin (n+1)) : 0≤Q b := by
    unfold Q
    exact Finset.sum_nonneg fun rows _ ↦ by
      split
      · apply Finset.sum_nonneg
        intro κ _
        apply mul_nonneg (openCofactorOrientationCoefficient_nonneg a (b,a) z rows _ κ)
        exact Finset.prod_nonneg fun v _ ↦
          (maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots v) _ _
            (openCofactorReferenceBeta_nonneg a (b,a) rows v) (sq_nonneg _)
            (center_notMem_kernelOrientationSlots κ v)).le
      · exact le_rfl
  have hC (b : Fin (n+1)) :
      openRightCofactorSquaredMean z (alignedVector a μ) (Fin.last n,a) (b,a)=
        ENNReal.ofReal ((B*Q b)/(P*S)) := by
    have hScale := openRightCofactorSquaredMean_mul_normalization a z μ hμ (b,a)
    rw [determinantMoment_openArbitraryRetained_eq_reference hW a (b,a) z μ hμ] at hScale
    rw [show pathLogMassIncrements μ=y from pathLogMassIncrements_pinnedProfileMass y] at hScale
    change ENNReal.ofReal (P*S) * _=ENNReal.ofReal (B*Q b) at hScale
    have hPS := mul_pos hP hS
    rw [ENNReal.ofReal_div_of_pos hPS]
    exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hPS).ne' ENNReal.ofReal_ne_top).mpr
      (by simpa only [mul_comm] using hScale)
  have hPref (b : Fin (n+1)) : μ b*B/(P*μ (Fin.last n))=U b := by
    have hAll : (∏ b, μ b)=P*μ (Fin.last n) := Fin.prod_univ_castSucc μ
    rw [← hAll]
    exact openRight_spectral_mass_eq y b
  have hRef : openRightComparisonReference a z y=∑ b,U b*Q b := by
    unfold openRightComparisonReference Q
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro rows _
    split
    · rename_i h
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro κ _
      have hT : openRightReferenceTerm y b (‖z‖^2) (kernelOrientationSlots κ)
          (openCofactorReferenceBeta a (b,a) rows)=U b*openCofactorBareReferenceTerm a (b,a) z rows κ y := by
        unfold openRightReferenceTerm openPathReferenceTerm openCofactorBareReferenceTerm
        rw [← mul_assoc,openRightSpectralMassAdjustment_mul_prefactor]
      rw [hT]
      ring
    · rename_i h
      simp [h]
  change openRightComparisonJacobian a z μ=_
  unfold openRightComparisonJacobian
  simp_rw [hC]
  rw [hRef,Finset.sum_div,ENNReal.ofReal_sum_of_nonneg
    (fun b _ ↦ div_nonneg (mul_nonneg (Real.exp_nonneg _) (hQ b)) hS.le),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← ENNReal.ofReal_mul (hμ b).le,← ENNReal.ofReal_mul (inv_nonneg.mpr (hμ (Fin.last n)).le)]
  apply congrArg ENNReal.ofReal
  change _=U b*Q b/S
  rw [← hPref]
  field_simp [(hμ (Fin.last n)).ne',hP.ne',hS.ne']

theorem measurable_openRightComparisonReference (hW : 0<W) (a : Fin W) (z : ℂ) :
    Measurable (openRightComparisonReference a z (n:=n)) := by
  let μ (y : Fin n → ℝ) := pinnedProfileMass (openPathCumulativeLog y)
  let v (y : Fin n → ℝ) := alignedVector a (μ y)
  have hμ : Measurable μ := continuous_pinnedProfileMass.measurable.comp
    (measurePreserving_openPathCumulativeLog n).measurable
  have hv : Measurable v := (continuous_alignedVector a).measurable.comp hμ
  have hC (b : Fin (n+1)) :
      Measurable (fun y ↦ openRightCofactorSquaredMean z (v y) (Fin.last n,a) (b,a)) := by
    let T (q : (Fin n → ℝ) × BandMatrix W (n+1)) := (v q.1,shiftedBandMatrix q.2 z)
    have hT : Measurable T := (hv.comp measurable_fst).prodMk
      ((continuous_shiftedBandMatrix z).measurable.comp measurable_snd)
    exact (ENNReal.measurable_ofReal.comp
      (((continuous_adjugate_apply (Fin.last n,a) (b,a)).measurable.comp
        (measurable_openKernelFullResidual_joint.comp hT)).norm.pow_const 2)).lintegral_prod_right'
  have hJ : Measurable (fun y ↦ openRightComparisonJacobian a z (μ y)) := by
    unfold openRightComparisonJacobian
    exact (ENNReal.measurable_ofReal.comp ((measurable_pi_apply (Fin.last n)).comp hμ).inv).mul
      (Finset.measurable_fun_sum _ fun b _ ↦
        (ENNReal.measurable_ofReal.comp ((measurable_pi_apply b).comp hμ)).mul (hC b))
  have hEq (y : Fin n → ℝ) :
      openRightComparisonReference a z y=
        (openRightComparisonJacobian a z (μ y)).toReal*openRightStandardization a n := by
    rw [openRightComparisonJacobian_eq_reference hW,ENNReal.toReal_ofReal
      (div_nonneg (openRightComparisonReference_nonneg a z y) (openRightStandardization_pos hW a n).le),
      div_mul_cancel₀ _ (openRightStandardization_pos hW a n).ne']
  rw [show openRightComparisonReference a z=(fun y ↦
    (openRightComparisonJacobian a z (μ y)).toReal*openRightStandardization a n) from funext hEq]
  exact (ENNReal.measurable_toReal.comp hJ).mul measurable_const

end NHBandPoisson
