module

public import NHBandPoisson.SpectralRowDensitySymmetry
public import NHBandPoisson.BoxMarkedRadialMass
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Cauchy–Schwarz turns the second inverse-mark moment into an upper
bound on the mean density in Proposition 5.1. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem lintegral_le_half_moments {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂μ)≤(μ Set.univ)^(1/2:ℝ)*(∫⁻ x, F x^2 ∂μ)^(1/2:ℝ) := by
  have hs : (0:ℝ)≤1/2 := by norm_num
  have h := ENNReal.lintegral_mul_norm_pow_le (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
    ((hF.pow_const (2:ℕ)).aemeasurable (μ := μ)) hs hs (by norm_num)
  have he (x : X) : (F x^2)^(1/2:ℝ)=F x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num [ENNReal.rpow_one]
  simpa only [ENNReal.one_rpow,one_mul,he,lintegral_const] using h

private theorem sum_half_moments_le {I : Type*} [Fintype I]
    (F G : I → ℝ≥0∞) :
    (∑ i, F i^(1/2:ℝ)*G i^(1/2:ℝ))≤(∑ i,F i)^(1/2:ℝ)*(∑ i,G i)^(1/2:ℝ) := by
  letI : MeasurableSpace I := ⊤
  letI : DiscreteMeasurableSpace I := ⟨fun _ ↦ trivial⟩
  have h := ENNReal.lintegral_mul_norm_pow_le
    (Measurable.of_discrete (f := F)).aemeasurable
    ((Measurable.of_discrete (f := G)).aemeasurable (μ := (Measure.count : Measure I)))
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simpa only [lintegral_count,tsum_fintype] using h

private theorem boxRowInverseWeightDensity_one_le_half_moments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ))
    (a : Site W ℓ) (z : ℂ)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a)) :
    boxRowInverseWeightDensity R a 1 z≤
      (boxRowInverseWeightDensity R a 0 z)^(1/2:ℝ)*
        (boxRowInverseWeightDensity R a 2 z)^(1/2:ℝ) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let J := BoxRowColumns P a
  let Ω := BandMatrix W ℓ × (J → ℂ)
  let ν := μ.prod (Measure.pi (fun _ : J ↦ entryLaw W))
  let F (p : Ω) := boxPinnedMarkedIntegrand P a z (fun _ ↦ 1) p.1 p.2
  let T (p : Ω) : ℂ × BandMatrix W ℓ := (z,gaussianPinnedBoxMatrix P p.1 z a p.2)
  let G (p : Ω) := (boxTotalSpectralMark R (T p).2 (T p).1)⁻¹
  have hF : Measurable F := measurable_boxPinnedMarkedIntegrand P a z measurable_const
  have hT : Measurable T := measurable_const.prodMk (measurable_gaussianPinnedBoxMatrix P z a)
  have hG : Measurable G := ((measurable_boxTotalSpectralMark R).comp hT).inv
  have hM (k : ℕ) : boxRowInverseWeightDensity R a k z = ∫⁻ p, G p^k ∂ν.withDensity F := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hF (hG.pow_const k)]
    unfold boxRowInverseWeightDensity
    rw [boxRowMarkedDensity_eq_lintegral_pinnedBox P a z μ hμ (measurable_boxSpectralInversePowerMark R k)]
    apply lintegral_congr
    intro p
    simp only [F,boxPinnedMarkedIntegrand,mul_one,G,T,boxSpectralInversePowerMark,Pi.pow_apply,Pi.mul_apply]
  rw [hM 0,hM 1,hM 2]
  simpa only [pow_one,pow_zero,lintegral_const,one_mul] using lintegral_le_half_moments (ν.withDensity F) hG

theorem boxMarkedDensity_inverse_one_le_half_moments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ)) (z : ℂ)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      ∀ a, μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a)) :
    let D (k : ℕ) := boxMarkedDensity (W := W) (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark R k) z
    D 1≤(D 0)^(1/2:ℝ)*(D 2)^(1/2:ℝ) := by
  let n := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  let F (k : ℕ) (i : Site W ℓ) := boxRowInverseWeightDensity R i k z
  let s (k : ℕ) := ∑ i, F k i
  have hs : (0:ℝ)≤1/2 := by norm_num
  change n*s 1≤(n*s 0)^(1/2:ℝ)*(n*s 2)^(1/2:ℝ)
  have hB : s 1 ≤ s 0^(1/2:ℝ)*s 2^(1/2:ℝ) :=
    (Finset.sum_le_sum (fun i _ ↦ boxRowInverseWeightDensity_one_le_half_moments R μ i z (hμ i))).trans
      (sum_half_moments_le (F 0) (F 2))
  refine (mul_le_mul_of_nonneg_left hB zero_le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs,ENNReal.mul_rpow_of_nonneg _ _ hs]
  calc
    _ = (n^(1/2:ℝ)*n^(1/2:ℝ))*(s 0^(1/2:ℝ)*s 2^(1/2:ℝ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hs hs,show (1/2:ℝ)+1/2=1 by norm_num,ENNReal.rpow_one]
    _ = _ := by ac_rfl

theorem boxMarkedDensity_inverse_zero_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    boxMarkedDensity (W := W) (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark R 0) z≤
      ENNReal.ofReal Real.pi⁻¹ := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  have hn : n≠0 := by simp [n,hW.ne',hℓ.ne']
  have hn' : n≠⊤ := ENNReal.natCast_ne_top _
  have hI (i : Site W ℓ) : boxRowInverseWeightDensity R i 0 z≤ENNReal.ofReal Real.pi⁻¹ := by
    unfold boxRowInverseWeightDensity boxSpectralInversePowerMark
    simp only [pow_zero]
    change boxRowMarkedDensity P i (fun _ ↦ 1) z≤_
    unfold boxRowMarkedDensity gaussianRowMarkedIntensity
    simp only [lintegral_const,measure_univ,mul_one]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal Real.pi⁻¹) (fun x ↦ ?_)).trans_eq ?_
    · apply ENNReal.ofReal_le_ofReal
      rw [← one_div Real.pi]
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by
        unfold gaussianRowSpectralVariance
        positivity)
    · rw [lintegral_const,measure_univ,mul_one]
  change n⁻¹*(∑ i, boxRowInverseWeightDensity R i 0 z)≤_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hI i)) zero_le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_site,← mul_assoc,ENNReal.inv_mul_cancel hn hn',one_mul]

end NHBandPoisson
