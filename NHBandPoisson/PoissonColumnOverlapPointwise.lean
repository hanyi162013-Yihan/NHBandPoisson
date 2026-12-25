module

public import NHBandPoisson.PoissonColumnOverlapSlice
public import NHBandPoisson.PoissonSingleRowSlice
public import NHBandPoisson.OpenShortPathSecondMoment

/-! Pointwise inverse-mark bounds in Proposition 6.1. The mark Γ on
the spectral slice can be evaluated on the shifted matrix. Consequently
any almost-everywhere moment bound extends to each point of a smaller bulk disk. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem boxTotalSpectralMark_shift (R : Fin n → Fin n → Prop) [DecidableRel R]
    (X : BandMatrix W n) (z : ℂ) :
    boxTotalSpectralMark R X z = boxTotalSpectralMark R (X-z • 1) 0 := by
  simp only [boxTotalSpectralMark,gaussianRowSpectralMark,pinDiagonalResidueWeight_eq_projector,
    norm_spectralResidueProjector_eq_shiftedAdjugate,gaussianRowSpectralVariance,
    pinnedRowCandidate,shiftedBandMatrix,zero_smul,sub_zero]

theorem lowerSemicontinuous_boxSigma_mark (P : BoxEntrySupport W n)
    [DecidablePred P] (hW : 0<W) (hn : 0<n) (hP : ∀ j, P (j,j))
    {H : ℂ × BandMatrix W n → ℝ≥0∞} (hH : Measurable H)
    (hShift : ∀ z X, H (z,X) = H (0,X-z • 1)) :
    LowerSemicontinuous (fun z ↦ ∫⁻ X, H (z,X) ∂boxSigma P z) := by
  have hF : Measurable (fun X ↦ H (0,X)) := hH.comp (measurable_const.prodMk measurable_id)
  have h := lowerSemicontinuous_lintegral_boxSigma_shift P hW hn hP hF
  simp_rw [← hShift] at h
  exact h

theorem lowerSemicontinuous_boxSigma_inverse_power (R : Fin n → Fin n → Prop)
    [DecidableRel R] (hW : 0<W) (hn : 0<n) (hR : ∀ j, R j j) (k : ℕ) :
    LowerSemicontinuous (fun z ↦ ∫⁻ X : BandMatrix W n, ((boxTotalSpectralMark R X z)⁻¹)^k
      ∂boxSigma (fun p ↦ R p.1.1 p.2.1) z) := by
  refine lowerSemicontinuous_boxSigma_mark (fun p ↦ R p.1.1 p.2.1)
    hW hn (fun j ↦ hR j.1) (measurable_boxSpectralInversePowerMark R k) ?_
  intro z X
  unfold boxSpectralInversePowerMark
  rw [boxTotalSpectralMark_shift R X z]

theorem poissonColumn_lowerSemicontinuous_le_bulk {f : ℂ → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {δ δ' : ℝ} {C : ℝ≥0∞} (hδ : δ<δ')
    (h : ∀ᵐ z : ℂ ∂volume, z ∈ bulk δ → f z≤C) (z : ℂ) (hz : z ∈ bulk δ') :
    f z ≤ C := by
  let S := {x : ℂ | ‖x‖^2<1-δ} ∩ f ⁻¹' Ioi C
  have hs : IsOpen S := (isOpen_lt (continuous_norm.pow 2) continuous_const).inter
    (hf.isOpen_preimage C)
  have hzero : volume S=0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro x hx hgood
    have h₁ : ‖x‖^2<1-δ := hx.1
    have h₂ : C<f x := hx.2
    exact h₂.not_ge (hgood (show x∈bulk δ from h₁.le))
  by_contra! hlt
  have hz' : ‖z‖^2 < 1-δ := lt_of_le_of_lt hz (by linarith only [hδ])
  exact (hs.measure_pos volume (show S.Nonempty from ⟨z,hz',hlt⟩)).ne' hzero

theorem boxSigma_inverse_power_le_of_ae (R : Fin n → Fin n → Prop)
    [DecidableRel R] (hW : 0<W) (hn : 0<n) (hR : ∀ j, R j j) (k : ℕ)
    {δ δ' : ℝ} {C : ℝ≥0∞} (hδ : δ<δ')
    (h : ∀ᵐ z : ℂ ∂volume, z ∈ bulk δ →
      boxMarkedDensity (W:=W) (fun p ↦ R p.1.1 p.2.1)
        (boxSpectralInversePowerMark R k) z ≤ C) (z : ℂ) (hz : z ∈ bulk δ') :
    (∫⁻ X : BandMatrix W n, ((boxTotalSpectralMark R X z)⁻¹)^k
      ∂boxSigma (fun p ↦ R p.1.1 p.2.1) z) ≤ C := by
  refine poissonColumn_lowerSemicontinuous_le_bulk
    (lowerSemicontinuous_boxSigma_inverse_power R hW hn hR k) hδ ?_ z hz
  filter_upwards [h] with x hx hx'
  exact (lintegral_boxSigma (fun p ↦ R p.1.1 p.2.1) x
    (measurable_boxSpectralInversePowerMark R k)).trans_le (hx hx')

end NHBandPoisson
