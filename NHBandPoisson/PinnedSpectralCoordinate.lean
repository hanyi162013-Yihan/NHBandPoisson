module

public import NHBandPoisson.RingFiberTranslation
public import NHBandPoisson.RingPinnedDensity

/-! Separate the spectral variable from the free projective coordinates
in the Kac–Rice identity. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev PinnedFreeCoordinates (i : Site W ℓ) := {j : Site W ℓ // j≠i} → ℂ

noncomputable def pinnedSpectralCoordinate (i : Site W ℓ) :
    BandVector W ℓ ≃ᵐ ℂ × PinnedFreeCoordinates i := by
  letI : Unique {j : Site W ℓ // j=i} :=
    ⟨⟨⟨i,rfl⟩⟩,fun j ↦ Subtype.ext j.property⟩
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site W ℓ ↦ ℂ) (fun j ↦ j=i)).trans
    ((MeasurableEquiv.funUnique {j : Site W ℓ // j=i} ℂ).prodCongr (MeasurableEquiv.refl _))

theorem pinnedSpectralCoordinate_apply (i : Site W ℓ) (x : BandVector W ℓ) :
    pinnedSpectralCoordinate i x=(x i,fun j ↦ x j.val) := rfl

theorem measurePreserving_pinnedSpectralCoordinate (i : Site W ℓ) :
    MeasurePreserving (pinnedSpectralCoordinate i) volume volume := by
  let : Unique {j : Site W ℓ // j=i} := ⟨⟨⟨i,rfl⟩⟩,fun j ↦ Subtype.ext j.property⟩
  let : Fintype {j : Site W ℓ // j=i} := Subtype.fintype _
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Site W ℓ ↦ (volume : Measure ℂ))
    (fun j ↦ j=i)
  let j₀ : {j : Site W ℓ // j=i} := ⟨i,rfl⟩
  have hEval : MeasurePreserving (fun x : {j : Site W ℓ // j=i} → ℂ ↦ x j₀)
      (Measure.pi (fun _ : {j : Site W ℓ // j=i} ↦ (volume : Measure ℂ))) (volume : Measure ℂ) :=
    ⟨measurable_pi_apply j₀,by
      change (Measure.pi (fun _ : {j : Site W ℓ // j=i} ↦ (volume : Measure ℂ))).map (Function.eval j₀)=volume
      have hErase : (Finset.univ : Finset {j : Site W ℓ // j=i}).erase j₀=∅ := by
        ext j
        simp [Subsingleton.elim j j₀]
      rw [Measure.pi_map_eval,hErase,Finset.prod_empty,one_smul]⟩
  exact (hEval.prod (MeasurePreserving.id (Measure.pi
    (fun _ : {j : Site W ℓ // j≠i} ↦ (volume : Measure ℂ))))).comp h

theorem pinnedSpectralCoordinate_symm_pin (i : Site W ℓ) (z : ℂ) (v : PinnedFreeCoordinates i) :
    (pinnedSpectralCoordinate i).symm (z,v) i=z := by
  exact congrArg Prod.fst ((pinnedSpectralCoordinate i).apply_symm_apply (z,v))

theorem pinnedSpectralCoordinate_symm_offPin (i : Site W ℓ) (z : ℂ) (v : PinnedFreeCoordinates i)
    (j : {j : Site W ℓ // j≠i}) :
    (pinnedSpectralCoordinate i).symm (z,v) j.val=v j := by
  exact congrFun (congrArg Prod.snd ((pinnedSpectralCoordinate i).apply_symm_apply (z,v))) j

theorem pinnedSpectralCoordinate_symm_eq_update (i : Site W ℓ) (z : ℂ) (v : PinnedFreeCoordinates i) :
    (pinnedSpectralCoordinate i).symm (z,v)=Function.update ((pinnedSpectralCoordinate i).symm (0,v)) i z := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [pinnedSpectralCoordinate_symm_pin]
  · rw [Function.update_of_ne hj,pinnedSpectralCoordinate_symm_offPin i z v ⟨j,hj⟩,
      pinnedSpectralCoordinate_symm_offPin i 0 v ⟨j,hj⟩]

theorem pinnedVector_update_at_pin (i : Site W ℓ) (x : BandVector W ℓ) (z : ℂ) :
    pinnedVector i (Function.update x i z)=pinnedVector i x := by
  funext j
  by_cases hj : j=i <;> simp [pinnedVector,hj,Function.update_of_ne]

theorem measurable_ringFiberSpectralCost : Measurable (ringFiberSpectralCost (W := W) (ℓ := ℓ)) := by
  unfold ringFiberSpectralCost neighborhoodMass blockMass
  fun_prop

theorem measurable_conditionedMatrix_joint :
    Measurable (fun p : (BandVector W ℓ × BandVector W ℓ) × BandRows W ℓ ↦
      conditionedMatrix p.1.1 p.1.2 p.2) := by
  unfold conditionedMatrix
  apply (measurable_matrixFromRows W ℓ).comp
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simp only [restoreRows,residualRows,gaussianRowResidual,gaussianRowLift,gaussianRowAction,
    rowCoefficients,Pi.add_apply,Pi.sub_apply]
  fun_prop

theorem lintegral_rightEigenpairCountingMeasure_fst {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : EigenpairMark W ℓ, F p.1 ∂rightEigenpairCountingMeasure W ℓ)=
      ∫⁻ z, F z ∂expectedSpectrum (matrixLaw W ℓ) := by
  unfold rightEigenpairCountingMeasure
  rw [lintegral_finsetSum_measure,lintegral_expectedSpectrum _ hF]
  have hJ (j : Fin (Fintype.card (Site W ℓ))) :
      Measurable (fun A : BandMatrix W ℓ ↦ F (orderedEigenvalues A j)) :=
    hF.comp (measurable_orderedEigenvalues.eval (a := j))
  rw [lintegral_finsetSum Finset.univ (fun j _ ↦ hJ j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact lintegral_map (hF.comp measurable_fst) (measurable_indexedRightEigenpair j)

end NHBandPoisson
