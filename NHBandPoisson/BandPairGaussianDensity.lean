module

public import NHBandPoisson.BandPairSplitLaw
public import NHBandPoisson.DiagonalDensity
public import NHBandPoisson.PairGaussianTranslation

/-! The product Gaussian density in the pair chart's matrix coordinates. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

noncomputable def bandPairActiveGaussianDensity (G : BandPairSupport ℓ) (A : BandMatrix W ℓ) : ℝ≥0∞ :=
  ∏ p : SupportedBoxEntry (G.entries W), entryDensity W (A p.val.1 p.val.2)

theorem measurable_bandPairActiveGaussianDensity (G : BandPairSupport ℓ) :
    Measurable (bandPairActiveGaussianDensity (W := W) G) := by
  unfold bandPairActiveGaussianDensity
  exact Finset.measurable_fun_prod _ (fun p _ ↦
    (measurable_entryDensity W).comp (measurable_id.eval_matrix (i := p.val.1) (j := p.val.2)))

private theorem bandPairSampleLaw_eq_withDensity_gaussianProduct (hW : 0<W) :
    (Measure.pi (fun _ : SupportedBoxEntry (G.entries W) ↦ entryLaw W))=(volume : Measure (SupportedBoxEntry (G.entries W) → ℂ)).withDensity
      (fun x ↦ ∏ p : SupportedBoxEntry (G.entries W), entryDensity W (x p)) := by
  simp_rw [entryLaw_eq_withDensity hW]
  exact pi_eq_withDensity_prod _ (fun _ ↦ measurable_entryDensity W)
    (fun _ ↦ by rw [← entryLaw_eq_withDensity hW]; infer_instance)

set_option maxHeartbeats 1500000 in
theorem lintegral_bandPairSplitCoordinatesLaw (hW : 0<W) (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r)
    {F : BandPairChartCoordinates q → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂bandPairSplitCoordinatesLaw q (entryLaw W)) =
      ∫⁻ x, bandPairActiveGaussianDensity G (assembleBandPairRows G (bandPairJoinRows q x))*F x := by
  let C := splitBandPairRows G W
  let T := bandPairSplitRows q ∘ C
  let J (x : BandPairChartCoordinates q) := assembleBandPairRows G (bandPairJoinRows q x)
  let E := bandPairSplitRowsEquiv q hq
  have hG : MeasurePreserving T ((Measure.pi (fun _ : SupportedBoxEntry (G.entries W) ↦ entryLaw W))) (bandPairSplitCoordinatesLaw q (entryLaw W)) :=
    (measurePreserving_bandPairSplitRows q hq (entryLaw W)).comp (measurePreserving_splitBandPairRows G W (entryLaw W))
  have hCv : MeasurePreserving C volume volume :=
    measurePreserving_splitBandPairRows G W volume
  have hV : MeasurePreserving T volume volume :=
    (measurePreserving_bandPairSplitRows q hq (volume : Measure ℂ)).comp hCv
  have hJoin : bandPairJoinRows q = E.symm := by
    funext u
    apply E.injective
    change bandPairSplitRows q (bandPairJoinRows q u)=E (E.symm u)
    rw [bandPairSplitRows_joinRows q hq,ContinuousLinearEquiv.apply_symm_apply]
  have hJ : Measurable J := by
    unfold J
    rw [hJoin]
    exact (continuous_assembleBandPairRows G).measurable.comp E.symm.continuous.measurable
  have hD (y : SupportedBoxEntry (G.entries W) → ℂ) :
      (∏ p, entryDensity W (y p))=bandPairActiveGaussianDensity G (J (T y)) := by
    have hA : J (T y)=assembleSupportedBox (G.entries W) y := by
      unfold J T
      rw [Function.comp_apply,bandPairJoinRows_splitRows,assembleBandPairRows_split]
    rw [hA]
    unfold bandPairActiveGaussianDensity
    exact Finset.prod_congr rfl (fun p _ ↦ by simp [assembleSupportedBox,p.property])
  let f (x : BandPairChartCoordinates q) := bandPairActiveGaussianDensity G (J x)*F x
  have hf : Measurable f := ((measurable_bandPairActiveGaussianDensity G).comp hJ).mul hF
  calc
    (∫⁻ x, F x ∂bandPairSplitCoordinatesLaw q (entryLaw W)) =
        ∫⁻ y, F (T y) ∂(Measure.pi (fun _ : SupportedBoxEntry (G.entries W) ↦ entryLaw W)) := (hG.lintegral_comp hF).symm
    _ = ∫⁻ y, f (T y) := by
      rw [bandPairSampleLaw_eq_withDensity_gaussianProduct (G := G) hW]
      have hP : Measurable (fun y : SupportedBoxEntry (G.entries W) → ℂ ↦ ∏ p, entryDensity W (y p)) :=
        Finset.measurable_fun_prod _ (fun p _ ↦ (measurable_entryDensity W).comp (measurable_pi_apply p))
      change (∫⁻ y, (F ∘ T) y ∂(volume : Measure (SupportedBoxEntry (G.entries W) → ℂ)).withDensity
        (fun y ↦ ∏ p, entryDensity W (y p)))=_
      rw [lintegral_withDensity_eq_lintegral_mul _ hP (hF.comp hG.measurable)]
      apply lintegral_congr
      intro y
      exact congrArg (fun a : ℝ≥0∞ ↦ a*F (T y)) (hD y)
    _ = _ := hV.lintegral_comp hf

end NHBandPoisson
