module

public import NHBandPoisson.BoxInverseMarkCauchy
public import NHBandPoisson.OpenKacRiceDensityIdentity
public import NHBandPoisson.RingPinnedDensity
public import NHBandPoisson.FiniteDensityRegularity
public import NHBandPoisson.UnfoldedRingMean

/-! Identify the first inverse moment with the ordinary density and
transfer the Cauchy–Schwarz upper bound to its continuous version. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_finiteOpenDensity_eq_boxMarkedInverseWeight (hW : 0<W) (hℓ : 0<ℓ) :
    finiteOpenDensity W ℓ =ᵐ[(volume : Measure ℂ)]
      boxMarkedDensity (W := W) (ℓ := ℓ) (fun p ↦ OpenAdjacent p.1.1 p.2.1) (boxSpectralInversePowerMark OpenAdjacent 1) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  have hMarked : Measurable (boxMarkedDensity P (boxSpectralInversePowerMark OpenAdjacent 1)) :=
    measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ ↦
      measurable_boxRowInverseWeightDensity OpenAdjacent i 1))
  apply ae_eq_of_lintegral_mul_spectralTest_eq ((measurable_gaussianSpectrumDensity _ _).const_mul _) hMarked
  intro F hF
  change (∫⁻ z, finiteOpenDensity W ℓ z*F z) =
    ∫⁻ z, boxMarkedDensity P (boxSpectralInversePowerMark OpenAdjacent 1) z*F z
  rw [lintegral_finiteOpenDensity_mul_test_eq hW hℓ F hF]
  exact lintegral_expectedSpectrum_inverseWeight OpenAdjacent hW hℓ (fun _ ↦ Or.inl rfl)
    (openMatrixLaw W ℓ) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
    (openMatrixLaw_eq_map_splitBoxRow W ℓ) F hF

private theorem boxMarkedInverseMoment_one_le_of_two
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ))
    (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      ∀ a, μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a))
    {C : ℝ} (hC : 0≤C)
    (h : boxMarkedDensity (W := W) (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark R 2) z≤ENNReal.ofReal C) :
    boxMarkedDensity (W := W) (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark R 1) z≤
      ENNReal.ofReal (Real.sqrt (C/Real.pi)) := by
  have hs : (0:ℝ)≤1/2 := by norm_num
  refine (boxMarkedDensity_inverse_one_le_half_moments R μ z hμ).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (boxMarkedDensity_inverse_zero_le R hW hℓ z) hs)
    (ENNReal.rpow_le_rpow h hs)).trans_eq ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hs,← ENNReal.ofReal_mul (by positivity : 0≤Real.pi⁻¹),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) hC) hs,Real.sqrt_eq_rpow,
    div_eq_mul_inv C Real.pi,mul_comm Real.pi⁻¹ C]

private theorem continuous_toReal_le_of_ae_le_bulk {f : ℂ → ℝ≥0∞}
    (hf : Continuous (fun z ↦ (f z).toReal)) (hFin : ∀ z, f z≠⊤)
    {δ δ' C : ℝ} (hδ : δ<δ')
    (h : ∀ᵐ z : ℂ ∂volume, z∈bulk δ → f z≤ENNReal.ofReal C)
    (z : ℂ) (hz : z∈bulk δ') : f z≤ENNReal.ofReal C := by
  let V : Set ℂ := {x | ‖x‖^2<1-δ} ∩ {x | (ENNReal.ofReal C).toReal<(f x).toReal}
  have hOpen : IsOpen V := (isOpen_lt (continuous_norm.pow 2) continuous_const).inter
    (isOpen_lt continuous_const hf)
  by_contra! hlt
  have hz₁ : ‖z‖^2<1-δ := lt_of_le_of_lt hz (by linarith only [hδ])
  have hz₂ : (ENNReal.ofReal C).toReal<(f z).toReal :=
    (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hFin z)).mpr hlt
  have hPos := hOpen.measure_pos (volume : Measure ℂ) (show V.Nonempty from ⟨z,hz₁,hz₂⟩)
  have hZero : volume V=0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro x hx hgood
    have hx' : ‖x‖^2<1-δ := hx.1
    exact hx.2.not_ge (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgood (show x∈bulk δ from hx'.le)))
  exact hPos.ne' hZero

theorem finiteOpenDensity_le_of_inverseMoment {δ δ' C : ℝ} (hδ : δ<δ') (hC : 0≤C)
    (hW : 0<W) (hℓ : 0<ℓ)
    (h : ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      boxMarkedDensity (W := W) (ℓ := ℓ) (fun p ↦ OpenAdjacent p.1.1 p.2.1)
        (boxSpectralInversePowerMark OpenAdjacent 2) z≤ENNReal.ofReal C)
    (z : ℂ) (hz : z∈bulk δ') : finiteOpenDensity W ℓ z≤ENNReal.ofReal (Real.sqrt (C/Real.pi)) := by
  refine continuous_toReal_le_of_ae_le_bulk (continuous_finiteOpenDensity_toReal hW hℓ) ?_ hδ ?_ z hz
  · intro x
    unfold finiteOpenDensity
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp [hW.ne',hℓ.ne']))
      (gaussianSpectrumDensity_ne_top _ (traceShiftVariance_pos hW hℓ) x)
  · filter_upwards [h,ae_finiteOpenDensity_eq_boxMarkedInverseWeight hW hℓ] with x hx hEq
    intro hx'
    rw [hEq]
    exact boxMarkedInverseMoment_one_le_of_two OpenAdjacent (openMatrixLaw W ℓ) hW hℓ x
      (openMatrixLaw_eq_map_splitBoxRow W ℓ) hC (hx hx')

theorem finiteRingDensity_le_of_inverseMoment {δ δ' C : ℝ} (hδ : δ<δ') (hC : 0≤C)
    (hW : 0<W) (hℓ : 4≤ℓ)
    (h : ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      boxMarkedDensity (W := W) (ℓ := ℓ) (fun p ↦ Adjacent p.1.1 p.2.1)
        (boxSpectralInversePowerMark Adjacent 2) z≤ENNReal.ofReal C)
    (z : ℂ) (hz : z∈bulk δ') : finiteRingDensity W ℓ z≤ENNReal.ofReal (Real.sqrt (C/Real.pi)) := by
  have hℓ' : 0<ℓ := by omega
  refine continuous_toReal_le_of_ae_le_bulk (continuous_finiteRingDensity_toReal hW hℓ')
    (finiteRingDensity_ne_top hW hℓ') hδ ?_ z hz
  filter_upwards [h,ae_finiteRingDensity_eq_boxMarkedInverseWeight hW hℓ] with x hx hEq
  intro hx'
  rw [hEq]
  exact boxMarkedInverseMoment_one_le_of_two Adjacent (matrixLaw W ℓ) hW hℓ' x
    (matrixLaw_eq_map_splitBoxRow W ℓ) hC (hx hx')

end NHBandPoisson
