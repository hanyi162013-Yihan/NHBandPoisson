module

public import NHBandPoisson.RevisedCoreSourceConditional

/-! Equation (6.8), integration over the source row. Both norm factors
on the right are evaluated on the same completed sample. Independence
is used only for the deleted row and its exterior. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

set_option maxHeartbeats 850000 in
theorem revisedCore_source_diagonal (hW : 0 < W) (d : Site W n → ℂ)
    (i : Site W n) (b : Fin n) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b 0
      (X + Matrix.diagonal d)) ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (3 * Real.sqrt 3) *
      ∫⁻ X, ENNReal.ofReal (‖revisedCoreInverseWindow i b (X + Matrix.diagonal d)‖ /
        ‖revisedCoreInverseWindow i i.1 (X + Matrix.diagonal d)‖) ∂openMatrixLaw W n := by
  let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let Z := assembleSplitBoxRow P i
  let Q (X : BandMatrix W n) := X + Matrix.diagonal d
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  let R (x : BoxRowExterior P i → ℂ) := Q (assembleBoxRowExterior P i x)
  let F (X : BandMatrix W n) := ENNReal.ofReal
    (revisedCoreNorm (Function.Embedding.refl _) i b 0 (Q X))
  let G (X : BandMatrix W n) := ENNReal.ofReal
    (‖revisedCoreInverseWindow i b (Q X)‖ / ‖revisedCoreInverseWindow i i.1 (Q X)‖)
  have hQ : Continuous Q := continuous_id.add continuous_const
  have mZ : Measurable Z := (continuous_assembleSplitBoxRow P i).measurable
  have mF : Measurable F := ((measurable_revisedCoreNorm (Function.Embedding.refl _)
    i b 0).comp hQ.measurable).ennreal_ofReal
  have mG : Measurable G := (((measurable_revisedCoreInverseWindow i b).norm.div
    (measurable_revisedCoreInverseWindow i i.1).norm).comp hQ.measurable).ennreal_ofReal
  have hm : MeasurePreserving Z (μ.prod ν) (openMatrixLaw W n) :=
    ⟨mZ,(openMatrixLaw_eq_map_splitBoxRow W n i).symm⟩
  have hz (x y) : Q (Z (x,y)) = addGaussianRow (R x) i e y := by
    unfold Q Z R assembleSplitBoxRow addGaussianRow
    dsimp only [Q,e]
    abel
  have hdet : ∀ᵐ p ∂μ.prod ν, (Q (Z p)).det ≠ 0 :=
    hm.quasiMeasurePreserving.ae (ae_revisedCore_diagonal_det hW d (Function.Embedding.refl _))
  have hminor : ∀ᵐ p ∂μ.prod ν, (principalMinor (Q (Z p)) i).det ≠ 0 :=
    hm.quasiMeasurePreserving.ae
      (ae_revisedCore_diagonal_det hW d (Function.Embedding.subtype (fun j ↦ j ≠ i)))
  change (∫⁻ X, F X ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (3 * Real.sqrt 3) * ∫⁻ X, G X ∂openMatrixLaw W n
  rw [← hm.lintegral_comp mF,← hm.lintegral_comp mG,
    lintegral_prod _ (show Measurable (fun p ↦ F (Z p)) from mF.comp mZ).aemeasurable,
    lintegral_prod _ (show Measurable (fun p ↦ G (Z p)) from mG.comp mZ).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hdet,Measure.ae_ae_of_ae_prod hminor] with x hd hx
  have hR : (principalMinor (R x) i).det ≠ 0 := by
    obtain ⟨y,hy⟩ := hx.exists
    have he := shiftedPrincipalMinor_addGaussianRow (R x) 0 i e y
    simp only [shiftedBandMatrix,zero_smul,sub_zero] at he
    change (principalMinor (Q (Z (x,y))) i).det ≠ 0 at hy
    rwa [hz,he] at hy
  have he : (∫⁻ y, G (Z (x,y)) ∂ν) = ENNReal.ofReal
      (‖revisedCoreWindow b (pinnedRowCandidate (R x) 0 i)‖ /
        ‖revisedCoreWindow i.1 (pinnedRowCandidate (R x) 0 i)‖) := by
    have hconst (c : ℝ≥0∞) : (∫⁻ _y, c ∂ν) = c := by rw [lintegral_const,measure_univ,mul_one]
    rw [← hconst (ENNReal.ofReal _)]
    apply lintegral_congr_ae
    filter_upwards [hd] with y hy
    change (Q (Z (x,y))).det ≠ 0 at hy
    rw [hz] at hy
    simp only [G,hz,revisedCore_source_refresh _ i b e y hy hR]
  simp only [he,F,hz]
  exact revisedCore_source_conditional hW i b (R x) hR

/-- The source integration in (6.8), with no restriction on the source
location. In particular both physical ends are allowed. -/
theorem revisedCore_source_integral (hW : 0 < W) (w : ℂ) (i : Site W n) (b : Fin n) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b 0
      (revisedCoreCompletion w X)) ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (3 * Real.sqrt 3) *
      ∫⁻ X, ENNReal.ofReal (‖revisedCoreInverseWindow i b (revisedCoreCompletion w X)‖ /
        ‖revisedCoreInverseWindow i i.1 (revisedCoreCompletion w X)‖) ∂openMatrixLaw W n :=
  revisedCore_source_diagonal hW (revisedCoreShift W n w) i b

end NHBandPoisson
