module

public import NHBandPoisson.CorrelationPinBounds
public import NHBandPoisson.CorrelationHolder
public import NHBandPoisson.PinnedSecondMomentBoundedWidths
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The pinned coordinate moments and the second inverse-mark moment
bound unweighted two-coordinate eigenvector observables at a row pin. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def gaussianPinnedSampleCoordinate (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a x : Site W ℓ) (u : Bool) (p : GaussianPinnedSample R a) : ℂ :=
  if u then gaussianPinnedSampleLeft R z a p x else gaussianPinnedSampleRight R z a p x

theorem measurable_gaussianPinnedSampleCoordinate (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a x : Site W ℓ) (u : Bool) :
    Measurable (gaussianPinnedSampleCoordinate R z a x u) := by
  cases u
  · exact measurable_gaussianPinnedSampleRight_apply R z a x
  · exact measurable_gaussianPinnedSampleLeft_apply R z a x

theorem gaussianPinnedSampleCoordinate_eq (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a x : Site W ℓ) (u : Bool) (p : GaussianPinnedSample R a) :
    let T := gaussianPinnedBoxMatrix (fun q : Site W ℓ × Site W ℓ ↦ R q.1.1 q.2.1) p.1 z a p.2
    gaussianPinnedSampleCoordinate R z a x u p=pinnedRowCandidate (eigenvectorSideMatrix u T) z a x := by
  cases u
  · intro T
    exact (congrFun (pinnedRowCandidate_gaussianPinnedBoxMatrix _ p.1 z a p.2) x).symm
  · intro T
    exact pinnedLeftFromRow_gaussianPinnedBoxMatrix _ p.1 z a x p.2

private theorem add_sq_le_four_add (x y : ℝ≥0∞) : (x+y)^2≤4*(x^2+y^2) := by
  have h : x+y≤2*max x y := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hM : (max x y)^2≤x^2+y^2 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le
    · rw [max_eq_left h]; exact le_add_of_nonneg_right zero_le
  exact (pow_le_pow_left' h 2).trans (by
    rw [mul_pow,show (2:ℝ≥0∞)^2=4 by norm_num]
    exact mul_le_mul' le_rfl hM)

set_option maxHeartbeats 2000000 in
theorem boxRowCorrelationDensity_le_of_moments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (z : ℂ)
    (a x y : Site W ℓ) (u v : Bool) {p : ℝ} (hp : 0≤p)
    (K A X Y : ℝ≥0∞) {G : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hG : Measurable G)
    (hμ : let P : BoxEntrySupport W ℓ := fun e ↦ R e.1.1 e.2.1
      μ=((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a))
    (hRegular : ∀ᵐ b ∂gaussianPinnedSampleLaw R a μ,
      (z,gaussianPinnedBoxMatrix (fun q : Site W ℓ × Site W ℓ ↦ R q.1.1 q.2.1) b.1 z a b.2)
      ∈boxSpectralRegularSet W ℓ)
    (hPoint : ∀ (B : BandMatrix W ℓ), (z,B)∈boxSpectralRegularSet W ℓ →
      boxSpectralInversePowerMark R 1 (z,B)*G (z,B)≤(K+boxSpectralInversePowerMark R 1 (z,B))*
        ENNReal.ofReal (‖pinnedRowCandidate (eigenvectorSideMatrix u B) z a x‖^p*
          ‖pinnedRowCandidate (eigenvectorSideMatrix v B) z a y‖^p))
    (hA : boxRowInverseWeightDensity R a 2 z≤A)
    (hX : (∫⁻ b,ENNReal.ofReal (‖gaussianPinnedSampleCoordinate R z a x u b‖^(4*p))
      ∂gaussianPinnedSampleLaw R a μ)≤X)
    (hY : (∫⁻ b,ENNReal.ofReal (‖gaussianPinnedSampleCoordinate R z a y v b‖^(4*p))
      ∂gaussianPinnedSampleLaw R a μ)≤Y) :
    boxRowMarkedDensity (fun q : Site W ℓ × Site W ℓ ↦ R q.1.1 q.2.1) a
      (fun q ↦ boxSpectralInversePowerMark R 1 q*G q) z≤
      (4*(K^2+A))^(1/2:ℝ)*(X^(1/4:ℝ)*Y^(1/4:ℝ)) := by
  let P : BoxEntrySupport W ℓ := fun q ↦ R q.1.1 q.2.1
  let ρ := gaussianPinnedSampleLaw R a μ
  let T (b : GaussianPinnedSample R a) : ℂ × BandMatrix W ℓ :=
    (z,gaussianPinnedBoxMatrix P b.1 z a b.2)
  let H (q : ℂ × BandMatrix W ℓ) := boxSpectralInversePowerMark R 1 q*G q
  let w (b : GaussianPinnedSample R a) := boxPinnedMarkedIntegrand P a z (fun _ ↦ 1) b.1 b.2
  let J (b : GaussianPinnedSample R a) := boxSpectralInversePowerMark R 1 (T b)
  let X' (b : GaussianPinnedSample R a) := ENNReal.ofReal (‖gaussianPinnedSampleCoordinate R z a x u b‖^p)
  let Y' (b : GaussianPinnedSample R a) := ENNReal.ofReal (‖gaussianPinnedSampleCoordinate R z a y v b‖^p)
  have hw : Measurable w := measurable_boxPinnedMarkedIntegrand P a z measurable_const
  have hT : Measurable T := measurable_const.prodMk (measurable_gaussianPinnedBoxMatrix P z a)
  have hJ : Measurable J := (measurable_boxSpectralInversePowerMark R 1).comp hT
  have hX' : Measurable X' := ENNReal.measurable_ofReal.comp
    ((measurable_gaussianPinnedSampleCoordinate R z a x u).norm.pow_const p)
  have hY' : Measurable Y' := ENNReal.measurable_ofReal.comp
    ((measurable_gaussianPinnedSampleCoordinate R z a y v).norm.pow_const p)
  have hw₁ (b : GaussianPinnedSample R a) : w b≤1 := by
    unfold w boxPinnedMarkedIntegrand
    simp only [mul_one]
    apply ENNReal.ofReal_le_one.mpr
    apply (div_le_one Real.pi_pos).mpr
    refine (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ?_)).trans
      (by linarith [Real.pi_gt_three])
    unfold gaussianRowSpectralVariance
    positivity
  have hJ2 : (∫⁻ b,w b*(J b)^2 ∂ρ)=boxRowInverseWeightDensity R a 2 z := by
    unfold boxRowInverseWeightDensity
    rw [boxRowMarkedDensity_eq_lintegral_pinnedBox P a z μ hμ (measurable_boxSpectralInversePowerMark R 2)]
    apply lintegral_congr
    intro b
    simp only [w,J,T,boxPinnedMarkedIntegrand,boxSpectralInversePowerMark,pow_one,mul_one]
  have hK2 : (∫⁻ b,w b*K^2 ∂ρ)≤K^2 := by
    calc
      _ ≤ ∫⁻ _ : GaussianPinnedSample R a,K^2 ∂ρ :=
        lintegral_mono (fun b ↦ (mul_le_mul' (hw₁ b) le_rfl).trans_eq (one_mul _))
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have hWeightedA : (∫⁻ b,w b*(K+J b)^(2:ℝ) ∂ρ)≤4*(K^2+A) := by
    simp only [ENNReal.rpow_ofNat]
    calc
      _ ≤ ∫⁻ b,4*(w b*K^2+w b*(J b)^2) ∂ρ := by
        apply lintegral_mono
        intro b
        change w b*(K+J b)^2≤4*(w b*K^2+w b*(J b)^2)
        exact (mul_le_mul' le_rfl (add_sq_le_four_add K (J b))).trans_eq (by
          rw [← mul_assoc,mul_comm (w b) 4,mul_assoc,mul_add])
      _ = 4*((∫⁻ b,w b*K^2 ∂ρ)+(∫⁻ b,w b*(J b)^2 ∂ρ)) := by
        have hA : Measurable (fun b ↦ w b*K^2) := hw.mul_const _
        have hB : Measurable (fun b ↦ w b*(J b)^2) := hw.mul (hJ.pow_const (2:ℕ))
        have hAB : Measurable (fun b ↦ w b*K^2+w b*(J b)^2) := hA.add hB
        rw [lintegral_const_mul _ hAB,lintegral_add_left hA]
      _ ≤ _ := mul_le_mul' le_rfl (add_le_add hK2 (hJ2 ▸ hA))
  have hPower (b : ℂ) : (ENNReal.ofReal (‖b‖^p))^(4:ℝ)=ENNReal.ofReal (‖b‖^(4*p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (x := ‖b‖^p) (p := (4:ℝ)) (by positivity) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _),
      mul_comm p 4]
  have hWeightedX : (∫⁻ b,w b*(X' b)^(4:ℝ) ∂ρ)≤X := by
    refine le_trans (lintegral_mono fun b ↦ ?_) hX
    change w b*(ENNReal.ofReal (‖gaussianPinnedSampleCoordinate R z a x u b‖^p))^(4:ℝ)≤_
    rw [hPower]
    exact (mul_le_mul' (hw₁ b) le_rfl).trans_eq (one_mul _)
  have hWeightedY : (∫⁻ b,w b*(Y' b)^(4:ℝ) ∂ρ)≤Y := by
    refine le_trans (lintegral_mono fun b ↦ ?_) hY
    change w b*(ENNReal.ofReal (‖gaussianPinnedSampleCoordinate R z a y v b‖^p))^(4:ℝ)≤_
    rw [hPower]
    exact (mul_le_mul' (hw₁ b) le_rfl).trans_eq (one_mul _)
  change boxRowMarkedDensity P a H z≤_
  have hH : Measurable H := (measurable_boxSpectralInversePowerMark R 1).mul hG
  rw [boxRowMarkedDensity_eq_lintegral_pinnedBox P a z μ hμ hH]
  calc
    _ ≤ ∫⁻ b,w b*((K+J b)*(X' b*Y' b)) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [hRegular] with b hb
      have h := hPoint (T b).2 hb
      change boxPinnedMarkedIntegrand P a z H b.1 b.2≤w b*((K+J b)*(X' b*Y' b))
      have hI : boxPinnedMarkedIntegrand P a z H b.1 b.2=w b*(J b*G (T b)) := by
        simp only [w,H,J,T,boxPinnedMarkedIntegrand,mul_one]
      rw [hI]
      unfold X' Y'
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply mul_le_mul' le_rfl
      rw [gaussianPinnedSampleCoordinate_eq,gaussianPinnedSampleCoordinate_eq]
      exact h
    _ ≤ _ := (lintegral_weighted_three_le_two_four_four ρ hw (hJ.const_add K) hX' hY').trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hWeightedA (by norm_num))
        (mul_le_mul' (ENNReal.rpow_le_rpow hWeightedX (by norm_num))
          (ENNReal.rpow_le_rpow hWeightedY (by norm_num))))

end NHBandPoisson
