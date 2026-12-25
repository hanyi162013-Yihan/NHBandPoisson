module

public import NHBandPoisson.KernelSphereLaw
public import NHBandPoisson.ComplexUnitaryMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Normalized Haar measure on finite complex unitary matrices
rotates each unit vector to the normalized Gaussian direction law. -/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Metric Function Topology TopologicalSpace
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

instance : IsTopologicalGroup (ComplexUnitary I) where
  continuous_mul :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := continuous_subtype_val.matrix_conjTranspose.subtype_mk _

instance : SecondCountableTopology (ComplexUnitary I) := by
  letI : SecondCountableTopology (Matrix I I ℂ) := (inferInstance : SecondCountableTopology (I → I → ℂ))
  exact IsInducing.subtypeVal.secondCountableTopology

theorem norm_complexUnitary_entry_le_one (U : ComplexUnitary I) (i j : I) : ‖U.val i j‖ ≤ 1 := by
  let v : I → ℂ := Pi.single j 1
  have hU := sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one U.val (complexUnitary_conjTranspose_mul U) v
  have hVec : U.val *ᵥ v = fun k ↦ U.val k j := by
    ext k
    simp [v]
  have hV : (∑ k, ‖v k‖ ^ 2) = 1 := by
    simp only [v, Pi.single_apply]
    simp_rw [apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2)]
    simp
  rw [hVec, hV] at hU
  have hLe : ‖U.val i j‖ ^ 2 ≤ 1 := hU ▸
    Finset.single_le_sum (f := fun k ↦ ‖U.val k j‖ ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U.val i j)]

theorem isClosed_set_complexUnitary :
    IsClosed ((ComplexUnitary I : Submonoid (Matrix I I ℂ)) : Set (Matrix I I ℂ)) := by
  rw [show ((ComplexUnitary I : Submonoid (Matrix I I ℂ)) : Set (Matrix I I ℂ)) =
      {A : Matrix I I ℂ | A * Aᴴ = 1} by ext A; exact Matrix.mem_unitaryGroup_iff]
  exact isClosed_eq (continuous_id.mul continuous_id.matrix_conjTranspose) continuous_const

instance : CompactSpace (ComplexUnitary I) := by
  apply isCompact_iff_compactSpace.mp
  let S : Set (Matrix I I ℂ) := {A | ∀ i j, A i j ∈ closedBall (0 : ℂ) 1}
  have hS : IsCompact S := isCompact_pi_infinite (fun _ : I ↦
    isCompact_pi_infinite (fun _ : I ↦ isCompact_closedBall (0 : ℂ) 1))
  refine hS.of_isClosed_subset isClosed_set_complexUnitary ?_
  intro A hA i j
  rw [mem_closedBall, dist_zero_right]
  exact norm_complexUnitary_entry_le_one ⟨A, hA⟩ i j

def complexUnitaryPositiveCompact : PositiveCompacts (ComplexUnitary I) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

def complexUnitaryHaar (I : Type*) [Fintype I] [DecidableEq I] : Measure (ComplexUnitary I) :=
  (Measure.haarMeasure complexUnitaryPositiveCompact).inv

instance : IsProbabilityMeasure (complexUnitaryHaar I) := by
  constructor
  rw [complexUnitaryHaar, Measure.inv, Measure.map_apply measurable_inv MeasurableSet.univ, preimage_univ]
  exact Measure.haarMeasure_self (K₀ := complexUnitaryPositiveCompact)

instance : IsMulRightInvariant (complexUnitaryHaar I) :=
  inferInstanceAs (IsMulRightInvariant (Measure.haarMeasure (complexUnitaryPositiveCompact (I := I))).inv)

theorem exists_complexUnitary_mulVec_eq {v w : I → ℂ}
    (hv : directionLengthSq v = 1) (hw : directionLengthSq w = 1) :
    ∃ U : ComplexUnitary I, U.val *ᵥ v = w := by
  by_cases hI : Nonempty I
  · obtain ⟨j⟩ := hI
    obtain ⟨U, hU, hU', hUv⟩ := exists_unitary_row j v hv
    obtain ⟨V, hV, hV', hVw⟩ := exists_unitary_row j w hw
    have hV'v : Vᴴ *ᵥ (Pi.single j (1 : ℂ)) = w := by
      ext i
      simp [hVw]
    have hU'v : Uᴴ *ᵥ (Pi.single j (1 : ℂ)) = v := by
      ext i
      simp [hUv]
    have hUv' : U *ᵥ v = Pi.single j 1 := by
      rw [← hU'v, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    let A : ComplexUnitary I := ⟨U, hU', hU⟩
    let B : ComplexUnitary I := ⟨V, hV', hV⟩
    refine ⟨B⁻¹ * A, ?_⟩
    change (Vᴴ * U) *ᵥ v = w
    rw [← Matrix.mulVec_mulVec, hUv', hV'v]
  · have : IsEmpty I := not_nonempty_iff.mp hI
    exact ⟨1, Subsingleton.elim _ _⟩

theorem map_complexUnitaryHaar_mulVec_eq_of_length_eq_one {v w : I → ℂ}
    (hv : directionLengthSq v = 1) (hw : directionLengthSq w = 1) :
    (complexUnitaryHaar I).map (fun U : ComplexUnitary I ↦ U.val *ᵥ v) =
      (complexUnitaryHaar I).map (fun U : ComplexUnitary I ↦ U.val *ᵥ w) := by
  obtain ⟨V, hV⟩ := exists_complexUnitary_mulVec_eq hv hw
  let f (U : ComplexUnitary I) := U.val *ᵥ v
  have hF : Measurable f := (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have hT := measurePreserving_mul_right (complexUnitaryHaar I) V
  calc
    _ = ((complexUnitaryHaar I).map (· * V)).map f := by rw [hT.map_eq]
    _ = _ := by
      rw [Measure.map_map hF hT.measurable]
      congr 1
      funext U
      change (U.val * V.val) *ᵥ v = U.val *ᵥ w
      rw [← Matrix.mulVec_mulVec, hV]


theorem map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw [Nonempty I] {v : I → ℂ}
    (hv : directionLengthSq v = 1) :
    (complexUnitaryHaar I).map (fun U : ComplexUnitary I ↦ U.val *ᵥ v) = kernelSphereLaw I := by
  let μ := complexUnitaryHaar I
  let ν := kernelSphereLaw I
  let f (U : ComplexUnitary I) := U.val *ᵥ v
  let F (p : ComplexUnitary I × (I → ℂ)) := p.1.val *ᵥ p.2
  have hF : Measurable F :=
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd).measurable
  have hf : Measurable f := (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  ext S hS
  let E := F ⁻¹' S
  have hE : MeasurableSet E := hF hS
  have hRight : ∀ᵐ w ∂ν, μ ((fun U ↦ (U, w)) ⁻¹' E) = μ.map f S := by
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I := I)] with w hw
    have hW : Measurable (fun U : ComplexUnitary I ↦ U.val *ᵥ w) :=
      (continuous_subtype_val.matrix_mulVec continuous_const).measurable
    change μ ((fun U : ComplexUnitary I ↦ U.val *ᵥ w) ⁻¹' S) = _
    rw [← Measure.map_apply hW hS]
    exact congrArg (fun M : Measure (I → ℂ) ↦ M S) (map_complexUnitaryHaar_mulVec_eq_of_length_eq_one hw hv)
  have hLeft (U : ComplexUnitary I) : ν (Prod.mk U ⁻¹' E) = ν S := by
    have h := kernelSphereLaw_measurePreserving_mulVec U.val (complexUnitary_mul_conjTranspose U)
    change ν ((fun w ↦ U.val *ᵥ w) ⁻¹' S) = _
    rw [← Measure.map_apply h.measurable hS, h.map_eq]
  calc
    μ.map f S = (μ.prod ν) E := by
      rw [Measure.prod_apply_symm hE, lintegral_congr_ae hRight, lintegral_const, measure_univ, mul_one]
    _ = ν S := by
      rw [Measure.prod_apply hE]
      simp_rw [hLeft, lintegral_const, measure_univ, mul_one]

end NHBandPoisson
