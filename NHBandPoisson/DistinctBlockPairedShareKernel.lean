module

public import NHBandPoisson.SelectedEigenlinePairedShareLaw
public import NHBandPoisson.EntryMarginals

/-! A finite family of same-row pairs in distinct blocks has the
product of the finite overlap kernels under independent block Haar rotations. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def canonicalPairedFamilyWithGeometry (n : ℕ)
    (p : (X × (I → ℝ)) × (I → Fin (n + 2) → ℂ)) : X × (I → ℝ × ℝ) :=
  (p.1.1, fun j ↦ canonicalScaledPairedGaussianShare n (p.1.2 j) (p.2 j))

theorem measurable_canonicalPairedFamilyWithGeometry (n : ℕ) :
    Measurable (canonicalPairedFamilyWithGeometry (I := I) (X := X) n) := by
  apply (measurable_fst.comp measurable_fst).prodMk
  apply Measurable.of_eval
  intro j
  have hj : Measurable (fun p : (X × (I → ℝ)) × (I → Fin (n + 2) → ℂ) ↦ (p.1.2 j, p.2 j)) :=
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_canonicalScaledPairedGaussianShare n).comp hj

def finitePairedShareFamilyWithGeometryLaw (n : ℕ)
    (Q : ProbabilityMeasure (X × (I → ℝ))) : ProbabilityMeasure (X × (I → ℝ × ℝ)) :=
  observationLaw ((Q : Measure (X × (I → ℝ))).prod
    (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2)))))
    (measurable_canonicalPairedFamilyWithGeometry n)

set_option maxHeartbeats 1700000 in
theorem map_blockUnitaryHaar_scaledCoordinateSharePairFamily {n L : ℕ}
    {b : I → Fin L} (hb : Injective b) (i : I → Fin (n + 2))
    {v w : I → Fin (n + 2) → ℂ}
    (hv : ∀ j, directionLengthSq (v j) = 1) (hw : ∀ j, directionLengthSq (w j) = 1) :
    (blockUnitaryHaar (n + 2) L).map (fun U j ↦ scaledUnitaryCoordinateSharePair n (v j) (w j) (i j) (U (b j))) =
      (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2)))).map
        (fun z j ↦ canonicalScaledPairedGaussianShare n (‖∑ k, conj (v j k) * w j k‖ ^ 2) (z j)) := by
  let H := ComplexUnitary (Fin (n + 2))
  let ν := complexUnitaryHaar (Fin (n + 2))
  let κ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))
  let F j := scaledUnitaryCoordinateSharePair n (v j) (w j) (i j)
  let G j := canonicalScaledPairedGaussianShare n (‖∑ k, conj (v j k) * w j k‖ ^ 2)
  let R (U : BlockUnitaryFamily (n + 2) L) : I → H := fun j ↦ U (b j)
  have hR : MeasurePreserving R (blockUnitaryHaar (n + 2) L) (Measure.pi (fun _ : I ↦ ν)) :=
    measurePreserving_pi_restrict_embedding ⟨b, hb⟩ ν
  have hF j : Measurable (F j) := measurable_scaledUnitaryCoordinateSharePair n (v j) (w j) (i j)
  have hG j : Measurable (G j) := (measurable_canonicalScaledPairedGaussianShare n).comp
    (measurable_const.prodMk measurable_id)
  have hJointF : Measurable (fun x : I → H ↦ fun j ↦ F j (x j)) :=
    Measurable.of_eval fun j ↦ (hF j).comp (measurable_pi_apply j)
  change (blockUnitaryHaar (n + 2) L).map ((fun x : I → H ↦ fun j ↦ F j (x j)) ∘ R) =
    (Measure.pi (fun _ : I ↦ κ)).map (fun x j ↦ G j (x j))
  rw [← Measure.map_map hJointF hR.measurable, hR.map_eq,
    Measure.pi_map_pi (fun j ↦ (hF j).aemeasurable), Measure.pi_map_pi (fun j ↦ (hG j).aemeasurable)]
  congr 1
  funext j
  exact map_scaledUnitaryCoordinateSharePair_eq_canonical n (hv j) (hw j) (i j)

end NHBandPoisson
