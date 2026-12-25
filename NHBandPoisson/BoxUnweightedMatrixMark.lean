module

public import NHBandPoisson.BoxUnmarkedSpectralDensity

/-! The row averaging formula recovers unweighted spectral sums of
matrix-dependent marks, including eigenvector observables. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 850000 in
theorem lintegral_boxUnweightedMatrixMark
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b, R b b)
    (μ : Measure (BandMatrix W ℓ))
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      ∀ i, μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    {G : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hG : Measurable G)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
      G (orderedEigenvalues A j,A)*F (orderedEigenvalues A j) ∂μ)=
      ∫⁻ z, (∑ i : Site W ℓ, boxRowMarkedDensity (fun p ↦ R p.1.1 p.2.1) i
        (fun p ↦ boxSpectralInversePowerMark R 1 p*G p) z)*F z := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let H (p : ℂ × BandMatrix W ℓ) := boxSpectralInversePowerMark R 1 p*G p
  let M (p : ℂ × BandMatrix W ℓ) := H p*F p.1
  let a : Site W ℓ := (⟨0,hℓ⟩,⟨0,hW⟩)
  have hH : Measurable H := (measurable_boxSpectralInversePowerMark R 1).mul hG
  have hM : Measurable M := hH.mul (hF.comp measurable_fst)
  have hEq : (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
      G (orderedEigenvalues A j,A)*F (orderedEigenvalues A j) ∂μ)=
      ∫⁻ A, ∑ i : Site W ℓ, boxRowMarkedSpectralSum P i M A ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hS,hC] with A hsa hca
    let Z (j : Fin (Fintype.card (Site W ℓ))) := orderedEigenvalues A j
    let E (i : Site W ℓ) : AdjacentRowColumns R i ↪ Site W ℓ :=
      Function.Embedding.subtype (fun x : Site W ℓ ↦ R i.1 x.1)
    change (∑ j,G (Z j,A)*F (Z j)) =
      ∑ i, ∑ j, gaussianRowSpectralMark W A (Z j) i (E i)*M (Z j,A)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    change G (Z j,A)*F (Z j)=boxTotalSpectralMark R A (Z j)*M (Z j,A)
    have hr := mem_boxSpectralRegularSet_orderedEigenvalues A hsa hca j
    have hne := boxTotalSpectralMark_ne_zero_of_regular R hW hR A (Z j) a hr
    have htop := boxTotalSpectralMark_ne_top R A (Z j)
    unfold M H boxSpectralInversePowerMark
    simp only [pow_one]
    rw [← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel hne htop,one_mul]
  rw [hEq,lintegral_finsetSum _ (fun i _ ↦ measurable_boxRowMarkedSpectralSum P i hM)]
  simp_rw [lintegral_boxRowMarkedSpectralSum P hW _ (hR _) μ (hμ _) hS hM]
  rw [← lintegral_finsetSum _ (fun i _ ↦ measurable_boxRowMarkedDensity P i hM)]
  apply lintegral_congr
  intro z
  have h (i : Site W ℓ) : boxRowMarkedDensity P i M z=boxRowMarkedDensity P i H z*F z :=
    boxRowMarkedDensity_mul_spectralTest P i hH F hF z μ (hμ i)
  simp_rw [h]
  rw [← Finset.sum_mul]

end NHBandPoisson
