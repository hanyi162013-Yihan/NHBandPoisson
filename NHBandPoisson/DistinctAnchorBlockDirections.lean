module

public import NHBandPoisson.EigenlineBlockDirectionLaw
public import Mathlib.Probability.Independence.Basic

/-! Independently rotating distinct blocks randomizes the selected
unit directions independently. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {W L : ℕ}

theorem map_blockUnitaryHaar_distinctAnchorShares (hW : 0 < W)
    (a : I → Fin L) (ha : Injective a) (v : I → Fin W → ℂ) (hv : ∀ i, directionLengthSq (v i) = 1) :
    (blockUnitaryHaar W L).map (fun U i ↦ squaredDirectionShares ((U (a i)).val *ᵥ v i)) =
      Measure.pi (fun _ : I ↦ sphericalCoordinateShareLaw W) := by
  have : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
  let μ := blockUnitaryHaar W L
  let F (i : I) (u : ComplexUnitary (Fin W)) := squaredDirectionShares (u.val *ᵥ v i)
  let X (i : I) (U : Fin L → ComplexUnitary (Fin W)) := F i (U (a i))
  have hF (i : I) : Measurable (F i) := measurable_squaredDirectionShares.comp
    (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have hX (i : I) : Measurable (X i) := (hF i).comp (measurable_pi_apply (a i))
  have hInd : iIndepFun (fun b (U : Fin L → ComplexUnitary (Fin W)) ↦ U b) μ := by
    exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hI : iIndepFun X μ := (hInd.precomp ha).comp F hF
  have hLaw := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp hI
  change μ.map (fun U i ↦ X i U) = _
  rw [hLaw]
  congr 1
  funext i
  have hA : Measurable (fun U : Fin L → ComplexUnitary (Fin W) ↦ U (a i)) := measurable_pi_apply (a i)
  change μ.map (F i ∘ fun U ↦ U (a i)) = _
  rw [← Measure.map_map (hF i) hA, show μ.map (fun U ↦ U (a i)) = complexUnitaryHaar (Fin W) from
    (measurePreserving_eval (fun _ : Fin L ↦ complexUnitaryHaar (Fin W)) (a i)).map_eq]
  change (complexUnitaryHaar (Fin W)).map (squaredDirectionShares ∘ fun u : ComplexUnitary (Fin W) ↦ u.val *ᵥ v i) = _
  rw [← Measure.map_map measurable_squaredDirectionShares
    (continuous_subtype_val.matrix_mulVec continuous_const).measurable,
    map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw (hv i), sphericalCoordinateShareLaw]

end NHBandPoisson
