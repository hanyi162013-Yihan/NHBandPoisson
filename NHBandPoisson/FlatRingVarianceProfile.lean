module

public import NHBandPoisson.RingVarianceProfile
public import NHBandPoisson.Intensity

/-! Flatten the original site indexing without changing the sampled law
or its characteristic polynomial. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

noncomputable def ringSiteEquivFin (W ℓ : ℕ) : Site W ℓ ≃ Fin (W*ℓ) :=
  (Fintype.equivFin (Site W ℓ)).trans (finCongr (card_site W ℓ))

noncomputable def flatRingVarianceProfile (W ℓ : ℕ) : Matrix (Fin (W*ℓ)) (Fin (W*ℓ)) ℝ :=
  let e := ringSiteEquivFin W ℓ
  (ringVarianceProfile W ℓ).submatrix e.symm e.symm

variable {W ℓ : ℕ}

theorem flatRingVarianceProfile_nonneg (i j : Fin (W*ℓ)) :
    0≤flatRingVarianceProfile W ℓ i j := ringVarianceProfile_nonneg _ _

theorem flatRingVarianceProfile_le (i j : Fin (W*ℓ)) :
    flatRingVarianceProfile W ℓ i j≤(3*(W:ℝ))⁻¹ := ringVarianceProfile_le _ _

theorem flatRingVarianceProfile_diag_pos (hW : 0<W) (i : Fin (W*ℓ)) :
    0<flatRingVarianceProfile W ℓ i i := by
  let r := (ringSiteEquivFin W ℓ).symm i
  change 0<ringVarianceProfile W ℓ r r
  unfold ringVarianceProfile
  rw [ite_eq_left (show Adjacent r.1 r.1 from Or.inl rfl)]
  positivity

theorem sum_flatRingVarianceProfile_row (hW : 0<W) (hℓ : 3≤ℓ) (i : Fin (W*ℓ)) :
    ∑ j, flatRingVarianceProfile W ℓ i j=1 := by
  let e := ringSiteEquivFin W ℓ
  change (∑ j, ringVarianceProfile W ℓ (e.symm i) (e.symm j))=1
  rw [e.symm.sum_comp (ringVarianceProfile W ℓ (e.symm i))]
  exact sum_ringVarianceProfile_row hW hℓ _

theorem sum_flatRingVarianceProfile_col (hW : 0<W) (hℓ : 3≤ℓ) (j : Fin (W*ℓ)) :
    ∑ i, flatRingVarianceProfile W ℓ i j=1 := by
  let e := ringSiteEquivFin W ℓ
  change (∑ i, ringVarianceProfile W ℓ (e.symm i) (e.symm j))=1
  rw [e.symm.sum_comp (fun i ↦ ringVarianceProfile W ℓ i (e.symm j))]
  exact sum_ringVarianceProfile_col hW hℓ _

noncomputable def flatRingSample (W ℓ : ℕ) (x : Fin (W*ℓ) × Fin (W*ℓ) → ℂ) :
    Matrix (Fin (W*ℓ)) (Fin (W*ℓ)) ℂ :=
  fun i j ↦ (Real.sqrt (flatRingVarianceProfile W ℓ i j):ℂ)*x (i,j)

theorem matrixLaw_map_reindex_eq_flatRingSample (hW : 0<W) :
    (matrixLaw W ℓ).map (Matrix.reindex (ringSiteEquivFin W ℓ) (ringSiteEquivFin W ℓ))=
      (Measure.pi (fun _ : Fin (W*ℓ) × Fin (W*ℓ) ↦ circularGaussian (1/2))).map
        (flatRingSample W ℓ) := by
  let J := Site W ℓ × Site W ℓ
  let K := Fin (W*ℓ) × Fin (W*ℓ)
  let e := ringSiteEquivFin W ℓ
  let E : J ≃ K := e.prodCongr e
  let μ := Measure.pi (fun _ : J ↦ circularGaussian (1/2))
  let ν := Measure.pi (fun _ : K ↦ circularGaussian (1/2))
  let U (x : J → ℂ) (p : K) := x (E.symm p)
  let A (x : J → ℂ) : BandMatrix W ℓ :=
    fun i j ↦ (Real.sqrt (ringVarianceProfile W ℓ i j):ℂ)*x (i,j)
  let B := flatRingSample W ℓ
  let C (A : BandMatrix W ℓ) := Matrix.reindex e e A
  have hA : Measurable A := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply (i,j)).const_mul _
  have hB : Measurable B := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply (i,j)).const_mul _
  have hC : Measurable C := (continuous_id.matrix_submatrix e.symm e.symm).measurable
  let V := MeasurableEquiv.piCongrLeft (fun _ : K ↦ ℂ) E
  have hV : MeasurePreserving V μ ν :=
    measurePreserving_piCongrLeft (fun _ : K ↦ circularGaussian (1/2)) E
  have hVU : ⇑V=U := by
    funext x p
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : K ↦ ℂ) E x (E.symm p)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hU : MeasurePreserving U μ ν := hVU ▸ hV
  have hEq : C ∘ A=B ∘ U := by
    funext x i j
    rfl
  change ((matrixLaw W ℓ).map C)=ν.map B
  rw [matrixLaw_eq_map_ringVarianceProfile hW]
  change (μ.map A).map C=ν.map B
  rw [Measure.map_map hC hA,hEq,← Measure.map_map hB hU.measurable,hU.map_eq]

end NHBandPoisson
