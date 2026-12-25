module

public import NHBandPoisson.ComplexUnitaryHaar

/-! The normalized Haar law is invariant on both sides and under
inversion. A row, conjugated into a column, has the spherical law. -/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Function
open scoped Matrix

namespace NHBandPoisson

theorem eq_probabilityMeasure_of_left_right_invariance {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsMulLeftInvariant μ] [IsMulRightInvariant ν] : μ = ν := by
  ext S hS
  let E := (fun x : G × G ↦ x.2 * x.1) ⁻¹' S
  have hE : MeasurableSet E := (measurable_snd.mul measurable_fst) hS
  have hLeft (x : G) : ν (Prod.mk x ⁻¹' E) = ν S :=
    (measurePreserving_mul_right ν x).measure_preimage hS.nullMeasurableSet
  have hRight (x : G) : μ ((fun y ↦ (y, x)) ⁻¹' E) = μ S :=
    (measurePreserving_mul_left μ x).measure_preimage hS.nullMeasurableSet
  calc
    μ S = (μ.prod ν) E := by
      rw [Measure.prod_apply_symm hE]
      simp_rw [hRight, lintegral_const, measure_univ, mul_one]
    _ = ν S := by
      rw [Measure.prod_apply hE]
      simp_rw [hLeft, lintegral_const, measure_univ, mul_one]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem complexUnitaryHaar_eq_haarMeasure :
    complexUnitaryHaar I = Measure.haarMeasure (complexUnitaryPositiveCompact (I := I)) := by
  have : IsProbabilityMeasure (Measure.haarMeasure (complexUnitaryPositiveCompact (I := I))) :=
    ⟨Measure.haarMeasure_self⟩
  exact (eq_probabilityMeasure_of_left_right_invariance _ _).symm

instance : IsMulLeftInvariant (complexUnitaryHaar I) := by
  rw [complexUnitaryHaar_eq_haarMeasure]
  infer_instance

theorem measurePreserving_inv_complexUnitaryHaar :
    MeasurePreserving (Inv.inv : ComplexUnitary I → ComplexUnitary I) (complexUnitaryHaar I) (complexUnitaryHaar I) := by
  refine ⟨measurable_inv, ?_⟩
  rw [complexUnitaryHaar_eq_haarMeasure (I := I)]
  exact complexUnitaryHaar_eq_haarMeasure

theorem map_complexUnitaryHaar_conjugated_row_eq_kernelSphereLaw (i : I) :
    (complexUnitaryHaar I).map (fun U : ComplexUnitary I ↦ fun j ↦ star (U.val i j)) = kernelSphereLaw I := by
  let : Nonempty I := ⟨i⟩
  let e : I → ℂ := Pi.single i 1
  have he : directionLengthSq e = 1 := by
    simp only [directionLengthSq, e, Pi.single_apply]
    simp_rw [apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2)]
    simp
  have hR : Measurable (fun U : ComplexUnitary I ↦ U.val *ᵥ e) :=
    (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  rw [show (fun U : ComplexUnitary I ↦ fun j ↦ star (U.val i j)) = (fun U : ComplexUnitary I ↦ U.val *ᵥ e) ∘ Inv.inv by
    funext U j
    change star (U.val i j) = (U.valᴴ *ᵥ e) j
    simp [e, Matrix.conjTranspose_apply]]
  rw [← Measure.map_map hR (measurePreserving_inv_complexUnitaryHaar (I := I)).measurable,
    (measurePreserving_inv_complexUnitaryHaar (I := I)).map_eq, map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw he]

end NHBandPoisson
