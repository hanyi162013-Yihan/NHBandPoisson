module

public import NHBandPoisson.OpenPencilLogMoment
public import NHBandPoisson.BandPencilPreimages

/-! Integrate the path derivative logarithm in the spectral parameter. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Polynomial

namespace NHBandPoisson

set_option maxHeartbeats 1650000 in
theorem exists_openRowResolventDerivative_absLog_regionIntegral_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ K>0, ∀ W ℓ : ℕ, 0<W → ∀ (i : Site W ℓ) (U : Set ℂ), MeasurableSet U → U⊆bulk δ →
      let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
      (∫⁻ A, ∫⁻ y, (∫⁻ z in U, ENNReal.ofReal |Real.log
        ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖|)
        ∂Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W) ∂openMatrixLaw W ℓ) ≤
        ENNReal.ofReal (K*Real.log (2*((W*ℓ:ℕ):ℝ)))*volume U := by
  obtain ⟨K,hK,hL⟩ := exists_openRowResolventDerivative_absLog_le hδ hδ'
  refine ⟨K,hK,?_⟩
  intro W ℓ hW i U hU hBulk e
  let X := BandMatrix W ℓ × (OpenRowColumns i → ℂ)
  let μ := openMatrixLaw W ℓ
  let ν := Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)
  let uVol := (volume : Measure ℂ).restrict U
  let G (p : X × ℂ) := rowResolventDerivativeValue p.1.1 i (embeddedGaussianRow e p.1.2) p.2
  let H (p : X × ℂ) := ENNReal.ofReal |Real.log ‖G p‖|
  let K₀ := ENNReal.ofReal (K*Real.log (2*((W*ℓ:ℕ):ℝ)))
  have hPair : Measurable (fun p : X ↦ (p.1,embeddedGaussianRow e p.2)) :=
    measurable_fst.prodMk ((measurable_embeddedGaussianRow e).comp measurable_snd)
  have hArg : Measurable (fun p : X × ℂ ↦ ((p.1.1,embeddedGaussianRow e p.1.2),p.2)) :=
    (hPair.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable G := (measurable_rowResolventDerivativeValue_joint i).comp hArg
  have hLog : Measurable (fun p ↦ Real.log ‖G p‖) := Real.measurable_log.comp hG.norm
  have hH : Measurable H := by
    simpa only [H,Real.norm_eq_abs] using hLog.norm.ennreal_ofReal
  have hEq (A : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) :
      (∫⁻ z, ENNReal.ofReal |Real.log ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖|
        ∂uVol) = ∫⁻ z, H ((A,y),z) ∂uVol := by
    let E := {z : ℂ | A.charpoly.IsRoot z}
    have hE : E.Finite := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic A).ne_zero
    have hAE : ∀ᵐ z : ℂ ∂volume, z∉E := by
      rw [ae_iff]
      push Not
      exact hE.measure_zero volume
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hAE] with z hz
    have hDet : (shiftedBandMatrix A z).det≠0 := by
      rw [← eval_shiftedDetPolynomial]
      exact fun h ↦ hz ((eval_shiftedDetPolynomial_eq_zero_iff_isRoot A z).mp h)
    rw [(hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hDet).deriv]
    rfl
  have hPoint (z : ℂ) (hz : z∈U) : (∫⁻ p, H (p,z) ∂μ.prod ν)≤K₀ := by
    have hm : Measurable (fun p : X ↦ H (p,z)) := hH.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hm.aemeasurable]
    have he : (∫⁻ A, ∫⁻ y, H ((A,y),z) ∂ν ∂μ) =
        ∫⁻ A, ∫⁻ y, ENNReal.ofReal |Real.log
          ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖| ∂ν ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_open_shiftedBandMatrix_det_ne_zero hW (ℓ := ℓ) z] with A hD
      apply lintegral_congr
      intro y
      rw [(hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hD).deriv]
      rfl
    rw [he]
    exact hL W ℓ hW z (hBulk hz) i
  have hInt : Measurable (fun p : X ↦ ∫⁻ z, H (p,z) ∂uVol) := hH.lintegral_prod_right
  change (∫⁻ A, ∫⁻ y, ∫⁻ z, ENNReal.ofReal |Real.log
    ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖| ∂uVol ∂ν ∂μ) ≤ _
  simp_rw [hEq]
  rw [← lintegral_prod _ hInt.aemeasurable,lintegral_lintegral_swap hH.aemeasurable]
  refine (setLIntegral_mono measurable_const hPoint).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ]

end NHBandPoisson
