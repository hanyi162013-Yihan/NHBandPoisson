module

public import NHBandPoisson.GaussianPinnedBoxMatrix
public import NHBandPoisson.BoxRowAveraging

/-! The joint sample used in the coupling gives the marked row
intensity with the original Gaussian exterior law. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def boxPinnedMarkedIntegrand (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a : Site W ℓ) (z : ℂ) (H : ℂ × BandMatrix W ℓ → ℝ≥0∞)
    (A : BandMatrix W ℓ) (ξ : BoxRowColumns P a → ℂ) : ℝ≥0∞ :=
  let e := Function.Embedding.subtype (fun j ↦ P (a,j))
  let v := gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z a e
  ENNReal.ofReal (Real.exp (-‖z‖^2/v)/Real.pi) * H (z,gaussianPinnedBoxMatrix P A z a ξ)

theorem measurable_boxPinnedMarkedIntegrand (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a : Site W ℓ) (z : ℂ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun p : BandMatrix W ℓ × (BoxRowColumns P a → ℂ) ↦
      boxPinnedMarkedIntegrand P a z H p.1 p.2) := by
  let E := Function.Embedding.subtype (fun j ↦ P (a,j))
  let V (A : BandMatrix W ℓ) := gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z a E
  have hV : Measurable V := by
    unfold V gaussianRowSpectralVariance gaussianRowActionVariance
    simp only [NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_ofNat,NNReal.coe_natCast,
      NNReal.coe_pow,coe_nnnorm]
    apply Measurable.const_mul
    exact Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pinnedRowCandidate_value z a j.val).norm.pow_const 2).const_mul _
  let f (A : BandMatrix W ℓ) := ENNReal.ofReal (Real.exp (-‖z‖^2/V A)/Real.pi)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp (measurable_const.div hV)).div_const _)
  exact (hf.comp measurable_fst).mul
    (hH.comp (measurable_const.prodMk (measurable_gaussianPinnedBoxMatrix P z a)))

theorem assembleSplitBoxRow_updateRow_zero (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a : Site W ℓ) (x : BoxRowExterior P a → ℂ) (v : BoxRowColumns P a → ℂ) :
    (assembleSplitBoxRow P a (x,v)).updateRow a 0 = assembleBoxRowExterior P a x := by
  ext j k
  by_cases hj : j=a
  · subst j
    rw [Matrix.updateRow_self]
    simp [assembleBoxRowExterior]
  · rw [Matrix.updateRow_ne hj]
    exact addGaussianRow_off_pin _ _ _ _ hj k

theorem gaussianPinnedBoxMatrix_assembleSplitBoxRow (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a : Site W ℓ) (z : ℂ) (x : BoxRowExterior P a → ℂ) (v ξ : BoxRowColumns P a → ℂ) :
    gaussianPinnedBoxMatrix P (assembleSplitBoxRow P a (x,v)) z a ξ =
      addGaussianRow (assembleBoxRowExterior P a x) a (Function.Embedding.subtype (fun j ↦ P (a,j)))
        (gaussianPinnedBoxRow P (assembleBoxRowExterior P a x) z a ξ) := by
  rw [gaussianPinnedBoxMatrix_eq_addGaussianRow,assembleSplitBoxRow_updateRow_zero]
  unfold gaussianPinnedBoxRow assembleSplitBoxRow
  rw [pinnedRowCandidate_addGaussianRow]

theorem boxRowMarkedDensity_eq_lintegral_pinnedBox (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a : Site W ℓ) (z : ℂ) (μ : Measure (BandMatrix W ℓ))
    (hμ : μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
      (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a))
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    boxRowMarkedDensity P a H z =
      ∫⁻ p, boxPinnedMarkedIntegrand P a z H p.1 p.2 ∂μ.prod (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W)) := by
  let σ := Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)
  let ν := Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W)
  let E := Function.Embedding.subtype (fun j ↦ P (a,j))
  let G (p : BandMatrix W ℓ × (BoxRowColumns P a → ℂ)) := boxPinnedMarkedIntegrand P a z H p.1 p.2
  let I (A : BandMatrix W ℓ) := ∫⁻ ξ, G (A,ξ) ∂ν
  have hG : Measurable G := measurable_boxPinnedMarkedIntegrand P a z hH
  have hI : Measurable I := hG.lintegral_prod_right'
  have hμ' : μ=(σ.prod ν).map (assembleSplitBoxRow P a) := hμ
  have hMeas : Measurable (assembleSplitBoxRow P a) := (continuous_assembleSplitBoxRow P a).measurable
  have hμF : IsFiniteMeasure μ := hμ' ▸ inferInstance
  change boxRowMarkedDensity P a H z = ∫⁻ p, G p ∂μ.prod ν
  rw [lintegral_prod _ hG.aemeasurable]
  change boxRowMarkedDensity P a H z = ∫⁻ A, I A ∂μ
  rw [hμ',lintegral_map hI hMeas]
  have hIprod : Measurable (fun x : (BoxRowExterior P a → ℂ) × (BoxRowColumns P a → ℂ) ↦
      I (assembleSplitBoxRow P a x)) := hI.comp hMeas
  rw [lintegral_prod _ hIprod.aemeasurable]
  unfold boxRowMarkedDensity
  apply lintegral_congr
  intro x
  let A := assembleBoxRowExterior P a x
  let K (ξ : BoxRowColumns P a → ℂ) := H (z,addGaussianRow A a E (gaussianPinnedBoxRow P A z a ξ))
  have hRow : Measurable (gaussianPinnedBoxRow P A z a) :=
    (continuous_gaussianRowAtAction (fun j ↦ pinnedRowCandidate A z a (E j))).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hK : Measurable K := hH.comp (measurable_const.prodMk
    ((continuous_addGaussianRow_joint a E).measurable.comp (measurable_const.prodMk hRow)))
  let c := ENNReal.ofReal (Real.exp (-‖z‖^2/
    gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z a E)/Real.pi)
  have hG' (v ξ : BoxRowColumns P a → ℂ) : G (assembleSplitBoxRow P a (x,v),ξ)=c*K ξ := by
    simp only [G,boxPinnedMarkedIntegrand,gaussianPinnedBoxMatrix_assembleSplitBoxRow]
    have hV : gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) (assembleSplitBoxRow P a (x,v)) z a E =
        gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z a E :=
      gaussianRowSpectralVariance_addGaussianRow _ A z a E v
    change ENNReal.ofReal (Real.exp (-‖z‖^2/
      gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) (assembleSplitBoxRow P a (x,v)) z a E)/Real.pi)*K ξ = c*K ξ
    rw [hV]
  have hEq (v : BoxRowColumns P a → ℂ) : I (assembleSplitBoxRow P a (x,v))=c*∫⁻ ξ, K ξ ∂ν := by
    simp_rw [I,hG',lintegral_const_mul _ hK]
  simp_rw [hEq,lintegral_const,measure_univ,mul_one]
  rfl

end NHBandPoisson
