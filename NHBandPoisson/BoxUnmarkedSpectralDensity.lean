module

public import NHBandPoisson.GaussianPinnedTraceWeight
public import NHBandPoisson.BoxMarkedIntensity
public import NHBandPoisson.MeanSpectralDensity

/-! Inverse total spectral marks recover the unweighted expected
count from the single-row averaging formula. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem boxTotalSpectralMark_ne_top (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) :
    boxTotalSpectralMark R A z≠⊤ := by
  unfold boxTotalSpectralMark
  apply ENNReal.sum_ne_top.mpr
  intro i _
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem boxTotalSpectralMark_ne_zero_of_regular
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hR : ∀ b, R b b)
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (h : (z,A)∈boxSpectralRegularSet W ℓ) :
    boxTotalSpectralMark R A z≠0 := by
  have hM (i : Site W ℓ) : (principalMinor (shiftedBandMatrix A z) i).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (h.2.2 i)
  have hInv := inv_boxTotalSpectralMark_eq_normalizedTrace R hW hR A h.1 h.2.1 a hM
  intro h0
  dsimp only at hInv
  rw [h0,ENNReal.inv_zero] at hInv
  exact ENNReal.ofReal_ne_top hInv.symm

theorem boxMarkedSpectralSum_inverse_eq_unweighted
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hR : ∀ b, R b b)
    (A : BandMatrix W ℓ) (a : Site W ℓ) (hS : A.charpoly.Separable)
    (hC : ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly) (F : ℂ → ℝ≥0∞) :
    boxMarkedSpectralSum (fun p ↦ R p.1.1 p.2.1)
      (fun p ↦ boxSpectralInversePowerMark R 1 p * F p.1) A =
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*∑ j, F (orderedEigenvalues A j) := by
  let Z (j : Fin (Fintype.card (Site W ℓ))) := orderedEigenvalues A j
  let E (i : Site W ℓ) : AdjacentRowColumns R i ↪ Site W ℓ :=
    Function.Embedding.subtype (fun x : Site W ℓ ↦ R i.1 x.1)
  let M (z : ℂ) := boxTotalSpectralMark R A z
  change (((W*ℓ:ℕ):ℝ≥0∞)⁻¹) * (∑ i, ∑ j,
      gaussianRowSpectralMark W A (Z j) i (E i) * ((M (Z j))⁻¹^1*F (Z j))) = _
  simp only [pow_one]
  apply congrArg (fun v : ℝ≥0∞ ↦ (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*v)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  change M (Z j)*((M (Z j))⁻¹ * F (Z j))=F (Z j)
  have hM : M (Z j)≠0 := boxTotalSpectralMark_ne_zero_of_regular R hW hR A _ a
    (mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j)
  rw [← mul_assoc,ENNReal.mul_inv_cancel hM (boxTotalSpectralMark_ne_top R A _),one_mul]

theorem boxRowMarkedDensity_mul_spectralTest (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H)
    (F : ℂ → ℝ≥0∞) (hF : Measurable F) (z : ℂ) (μ : Measure (BandMatrix W ℓ))
    (hμ : μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
      (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i)) :
    boxRowMarkedDensity P i (fun p ↦ H p * F p.1) z = boxRowMarkedDensity P i H z * F z := by
  let T (p : ℂ × BandMatrix W ℓ) := H p * F p.1
  have hT : Measurable T := hH.mul (hF.comp measurable_fst)
  rw [show (fun p : ℂ × BandMatrix W ℓ ↦ H p * F p.1)=T from rfl,
    boxRowMarkedDensity_eq_lintegral_pinnedBox P i z μ hμ hT,
    boxRowMarkedDensity_eq_lintegral_pinnedBox P i z μ hμ hH]
  have h (A : BandMatrix W ℓ) (ξ : BoxRowColumns P i → ℂ) :
      boxPinnedMarkedIntegrand P i z T A ξ=boxPinnedMarkedIntegrand P i z H A ξ * F z := by
    simp only [boxPinnedMarkedIntegrand,T,mul_assoc]
  simp_rw [h]
  exact lintegral_mul_const _ (measurable_boxPinnedMarkedIntegrand P i z hH)

theorem lintegral_expectedSpectrum_inverseWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b, R b b) (μ : Measure (BandMatrix W ℓ))
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      ∀ i, μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ z, F z ∂expectedSpectrum μ) =
      ∫⁻ z, boxMarkedDensity (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark (W := W) R 1) z * F z := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let H := boxSpectralInversePowerMark (W := W) R 1
  let M (p : ℂ × BandMatrix W ℓ) := H p * F p.1
  let a : Site W ℓ := (⟨0,hℓ⟩,⟨0,hW⟩)
  let c := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hH : Measurable H := measurable_boxSpectralInversePowerMark R 1
  have hM : Measurable M := hH.mul (hF.comp measurable_fst)
  have hCount : Measurable (fun A : BandMatrix W ℓ ↦ ∑ j, F (orderedEigenvalues A j)) :=
    Finset.measurable_fun_sum _ fun j _ ↦ hF.comp (measurable_orderedEigenvalues.eval (a := j))
  rw [lintegral_expectedSpectrum μ hF,← lintegral_const_mul c hCount]
  have hEq : (∫⁻ A, c*(∑ j, F (orderedEigenvalues A j)) ∂μ)=
      ∫⁻ A, boxMarkedSpectralSum P M A ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hS,hC] with A ha hm
    exact (boxMarkedSpectralSum_inverse_eq_unweighted R hW hR A a ha hm F).symm
  rw [hEq,lintegral_boxMarkedSpectralSum P μ hM
    (fun i ↦ lintegral_boxRowMarkedSpectralSum P hW i (hR _) μ (hμ i) hS hM)]
  apply lintegral_congr
  intro z
  unfold boxMarkedDensity
  simp_rw [show ∀ i, boxRowMarkedDensity P i M z=boxRowMarkedDensity P i H z*F z from
    fun i ↦ boxRowMarkedDensity_mul_spectralTest P i hH F hF z μ (hμ i)]
  rw [← Finset.sum_mul,mul_assoc]

end NHBandPoisson
