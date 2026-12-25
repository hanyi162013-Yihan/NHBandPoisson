module

public import NHBandPoisson.GinibreEigenlineMicroscopicMassMoment
public import NHBandPoisson.WindowEigenlineFailureProbability

/-! The block-mass deviations of all right and left eigenlines on a
fixed microscopic disk are tight at the wide-band scale. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 6300000 in
theorem exists_measure_ginibreMicroscopicDiskMassFailures_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ {a : ℂ},a∈bulk δ → ∀ {R : ℝ},0≤R →
      let W := 1+n
      let N := W*(l+1)
      R/Real.sqrt (N:ℝ)≤δ/8 →
      ∀ {t : ℝ},0<t →
      let B := closedBall a (R/Real.sqrt (N:ℝ))
      let s := Real.sqrt ((l+1:ℝ)/W)
      let S := {P : BandMatrix W (l+1) | ginibreEigenlineBlockMassDeviation P≤t*s}
      matrixLaw W (l+1) (eigenlineWindowFailures B S)≤
        2*(ENNReal.ofReal (Real.pi*R^2)*C)*(ENNReal.ofReal (t^m))⁻¹ := by
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_lintegral_ginibreMicroscopicDiskEigenlineMassMoment_le hδ hδ' m
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hRatio a ha R hR W N hSize t ht B s S
  let ν := matrixLaw W (l+1)
  let f (p : EigenpairMark W (l+1)) :=
    B.indicator (fun _ ↦ ENNReal.ofReal (ginibreEigenlineBlockMassDeviation p.2^m)) p.1
  let b := ENNReal.ofReal (Real.pi*R^2)*C
  let e := ENNReal.ofReal (s^m)
  let r := ENNReal.ofReal (t^m)
  let D := B×ˢSᶜ
  have hS : MeasurableSet S := measurableSet_le measurable_ginibreEigenlineBlockMassDeviation measurable_const
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet.prod hS.compl
  have hs : 0<s := Real.sqrt_pos.mpr (div_pos (by positivity) (by unfold W; positivity))
  have he : e≠0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hs m)
  have hr : r≠0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht m)
  have hProd : ENNReal.ofReal ((t*s)^m)=r*e := by
    rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg ht.le _)]
  have hPoint (p : EigenpairMark W (l+1)) : D.indicator (fun _ ↦ r*e) p≤f p := by
    by_cases hp : p∈D
    · rw [indicator_of_mem hp]
      have hpB : p.1∈B := hp.1
      have hpS : t*s<ginibreEigenlineBlockMassDeviation p.2 := lt_of_not_ge hp.2
      change _≤B.indicator (fun _ ↦ ENNReal.ofReal (ginibreEigenlineBlockMassDeviation p.2^m)) p.1
      rw [indicator_of_mem hpB,← hProd]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg ht.le hs.le) hpS.le _)
    · rw [indicator_of_notMem hp]
      exact zero_le
  have hTest (μ : Measure (EigenpairMark W (l+1)))
      (hμ : (∫⁻ p,f p ∂μ)≤b*e) : μ D≤b*r⁻¹ := by
    have hm := (lintegral_mono (μ:=μ) hPoint).trans hμ
    rw [lintegral_indicator hD,lintegral_const,Measure.restrict_apply_univ] at hm
    have h := mul_le_mul' (a:=((r*e)⁻¹)) le_rfl hm
    rw [← mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero hr he)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),one_mul] at h
    refine h.trans_eq ?_
    rw [ENNReal.mul_inv,show r⁻¹*e⁻¹*(b*e)=b*r⁻¹*(e*e⁻¹) by ac_rfl,
      ENNReal.mul_inv_cancel he ENNReal.ofReal_ne_top,mul_one]
    · exact Or.inl hr
    · exact Or.inl ENNReal.ofReal_ne_top
  obtain ⟨hR',hL'⟩ := H hL hW hRatio ha hR hSize
  have hBE : ENNReal.ofReal (Real.pi*R^2)*(C*e)=b*e := (mul_assoc _ _ _).symm
  have hRight : (rightEigenpairCountingMeasure W (l+1)) D≤b*r⁻¹ := hTest _ (hR'.trans_eq hBE)
  have hLeft : (leftEigenpairCountingMeasure W (l+1)) D≤b*r⁻¹ := hTest _ (hL'.trans_eq hBE)
  have h₁ := (measure_exists_indexedEigenpair_le_count ν _ measurable_indexedRightEigenpair hD).trans hRight
  have h₂ := (measure_exists_indexedEigenpair_le_count ν _ measurable_indexedLeftEigenpair hD).trans hLeft
  refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  change b*r⁻¹+b*r⁻¹=2*b*r⁻¹
  rw [← two_mul,← mul_assoc]

end NHBandPoisson
