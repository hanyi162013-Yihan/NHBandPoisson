module

public import NHBandPoisson.SpectralRowReindex
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Admissible site permutations preserve the density of the
inverse-weighted row mark. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_eq_of_lintegral_mul_spectralTest_eq {f g : ℂ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ F : ℂ → ℝ≥0∞, Measurable F → (∫⁻ z, f z*F z)=(∫⁻ z, g z*F z)) :
    f =ᵐ[(volume : Measure ℂ)] g := by
  apply (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable).mp
  ext S hS
  let F : ℂ → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  rw [withDensity_apply _ hS,withDensity_apply _ hS,← lintegral_indicator hS,← lintegral_indicator hS]
  have hEq (u : ℂ → ℝ≥0∞) (z : ℂ) : u z*F z=S.indicator u z := by
    by_cases hz : z∈S <;> simp [F,hz]
  simpa only [hEq] using h F hF

noncomputable def boxRowInverseWeightDensity (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (i : Site W ℓ) (k : ℕ) : ℂ → ℝ≥0∞ :=
  boxRowMarkedDensity (fun p ↦ R p.1.1 p.2.1) i (boxSpectralInversePowerMark R k)

theorem measurable_boxRowInverseWeightDensity (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (i : Site W ℓ) (k : ℕ) : Measurable (boxRowInverseWeightDensity R i k) :=
  measurable_boxRowMarkedDensity _ i (measurable_boxSpectralInversePowerMark R k)

theorem boxRowInverseWeightSpectralSum_submatrix_siteEquiv
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W)
    (A : BandMatrix W ℓ) (e : Site W ℓ ≃ Site W ℓ) (i : Site W ℓ) (k : ℕ)
    (he : ∀ x y, R (e x).1 (e y).1 ↔ R x.1 y.1)
    (hS : A.charpoly.Separable) (hC : ∀ a, IsCoprime A.charpoly (principalMinor A a).charpoly)
    (F : ℂ → ℝ≥0∞) :
    let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
    let H := fun p : ℂ × BandMatrix W ℓ ↦ boxSpectralInversePowerMark R k p*F p.1
    boxRowMarkedSpectralSum P i H (A.submatrix e e)=boxRowMarkedSpectralSum P (e i) H A := by
  let B := A.submatrix e e
  have hE : orderedEigenvalues B=orderedEigenvalues A :=
    orderedEigenvalues_eq_of_charpoly_eq (charpoly_submatrix_siteEquiv A e)
  dsimp only
  unfold boxRowMarkedSpectralSum
  change (∑ j, _ * _) = ∑ j, _ * _
  simp only [show orderedEigenvalues (A.submatrix e e)=orderedEigenvalues A from hE]
  apply Finset.sum_congr rfl
  intro j _
  let z := orderedEigenvalues A j
  have hReg : (z,A)∈boxSpectralRegularSet W ℓ := mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j
  rw [gaussianRowSpectralMark_submatrix_siteEquiv R hW A e z i he hReg]
  simp only [boxSpectralInversePowerMark]
  rw [boxTotalSpectralMark_submatrix_siteEquiv R hW A e (orderedEigenvalues A j) he hReg]

set_option maxHeartbeats 600000 in
theorem ae_boxRowInverseWeightDensity_eq_of_reindex
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hR : ∀ b, R b b)
    (μ : Measure (BandMatrix W ℓ)) (i : Site W ℓ) (k : ℕ) (e : Site W ℓ ≃ Site W ℓ)
    (he : ∀ x y, R (e x).1 (e y).1 ↔ R x.1 y.1)
    (hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ μ)
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ, ∀ a, IsCoprime A.charpoly (principalMinor A a).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      ∀ a, μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a)) :
    boxRowInverseWeightDensity R i k =ᵐ[(volume : Measure ℂ)] boxRowInverseWeightDensity R (e i) k := by
  apply ae_eq_of_lintegral_mul_spectralTest_eq (measurable_boxRowInverseWeightDensity R i k)
    (measurable_boxRowInverseWeightDensity R (e i) k)
  intro F hF
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let H := boxSpectralInversePowerMark (W := W) R k
  let M (p : ℂ × BandMatrix W ℓ) := H p*F p.1
  have hH : Measurable H := measurable_boxSpectralInversePowerMark R k
  have hM : Measurable M := hH.mul (hF.comp measurable_fst)
  have hm (a : Site W ℓ) : (∫⁻ z, boxRowInverseWeightDensity R a k z*F z) =
      ∫⁻ A, boxRowMarkedSpectralSum P a M A ∂μ := by
    change (∫⁻ z, boxRowMarkedDensity P a H z*F z) = _
    have hTest (z : ℂ) : boxRowMarkedDensity P a M z=boxRowMarkedDensity P a H z*F z :=
      boxRowMarkedDensity_mul_spectralTest P a hH F hF z μ (hμ a)
    simp_rw [← hTest]
    exact (lintegral_boxRowMarkedSpectralSum P hW a (hR _) μ (hμ a) hS hM).symm
  rw [hm i,hm (e i)]
  refine (hMap.lintegral_comp (measurable_boxRowMarkedSpectralSum P i hM)).symm.trans ?_
  apply lintegral_congr_ae
  filter_upwards [hS,hC] with A ha hc
  exact boxRowInverseWeightSpectralSum_submatrix_siteEquiv R hW A e i k he ha hc F

end NHBandPoisson
