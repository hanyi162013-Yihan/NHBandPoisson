module

public import PeriodicBands.OriginalProfileResolvent
public import EllipticLaw.Appendix.NormalizedHeightStructure

/-! # Holomorphy, bounds and height structure of the actual normalized mean block -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalizedOriginalMeanBlock (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  normalizedVertexBlock (expectedOriginalProfileResolvent laws S D ξ)

theorem normalizedOriginalMeanBlock_norm_le [Nonempty ι] (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ‖normalizedOriginalMeanBlock laws S D ξ‖ ≤ 2 / ξ.im := by
  have h := normalizedVertexBlock_norm_le_of_entries
    (expectedOriginalProfileResolvent laws S D ξ) (by positivity : 0 ≤ 1 / ξ.im)
    (fun a b => (matrix_entry_norm_le_operator _ a b).trans (expectedOriginalProfileResolvent_norm_le laws S D hξ))
  exact h.trans_eq (by ring)

theorem normalizedOriginalMeanBlock_differentiableAt (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    DifferentiableAt ℂ (normalizedOriginalMeanBlock laws S D) ξ := by
  have hd := hasDerivAt_expectedHermitianResolvent (originalFlatEntryMeasure laws)
    (fun x => hermitization (varianceProfileMatrix S D x)) (original_profile_hermitization_continuous S D)
    (fun _ => hermitization_isHermitian _) hξ
  have h := (normalizedVertexBlockLinear (ι := ι)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ξ hd
  exact h.differentiableAt

theorem normalizedOriginalMeanBlock_lipschitz [Nonempty ι] (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ ζ : ℂ} (hξ : 0 < ξ.im) (hζ : 0 < ζ.im) :
    ‖normalizedOriginalMeanBlock laws S D ξ - normalizedOriginalMeanBlock laws S D ζ‖ ≤
      2 * ‖ξ - ζ‖ / (ξ.im * ζ.im) := by
  have hm : ‖expectedOriginalProfileResolvent laws S D ξ - expectedOriginalProfileResolvent laws S D ζ‖ ≤
      ‖ξ - ζ‖ / (ξ.im * ζ.im) :=
    expectedHermitianResolvent_lipschitz_bound _ _ (original_profile_hermitization_continuous S D)
      (fun _ => hermitization_isHermitian _) hξ hζ
  have he : normalizedOriginalMeanBlock laws S D ξ - normalizedOriginalMeanBlock laws S D ζ =
      normalizedVertexBlock (expectedOriginalProfileResolvent laws S D ξ - expectedOriginalProfileResolvent laws S D ζ) :=
    (normalizedVertexBlockLinear.map_sub _ _).symm
  rw [he]
  have h := normalizedVertexBlock_norm_le_of_entries _ (by positivity : 0 ≤ ‖ξ - ζ‖ / (ξ.im * ζ.im))
    (fun a b => (matrix_entry_norm_le_operator _ a b).trans hm)
  exact h.trans_eq (by ring)

theorem normalizedOriginalMeanBlock_apply_integral (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (a b : Fin 2) :
    normalizedOriginalMeanBlock laws S D ξ a b =
      ∫ x, normalizedVertexBlock (originalProfileResolvent S D ξ x) a b ∂originalFlatEntryMeasure laws := by
  let L := (normalizedVertexBlockLinear (ι := ι)).toContinuousLinearMap
  have hR := originalProfileResolvent_integrable laws S D hξ
  have h1 := L.integral_comp_comm hR
  have h2 := (matrixEntryCLM a b).integral_comp_comm (L.integrable_comp hR)
  exact (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A a b) h1).symm.trans h2.symm

theorem normalizedOriginalMeanBlock_height_diagonal [Nonempty ι] (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (a : Fin 2) :
    normalizedOriginalMeanBlock laws S D ((η : ℂ) * Complex.I) a a =
      ((expectedRegularizedHeightTrace (originalFlatEntryMeasure laws) (varianceProfileMatrix S D) η : ℝ) : ℂ) * Complex.I := by
  have hξ : 0 < (((η : ℂ) * Complex.I).im) := by simpa using! hη
  rw [normalizedOriginalMeanBlock_apply_integral laws S D hξ]
  simp_rw [originalProfileResolvent, normalizedVertexBlock_height_diagonal _ hη a]
  rw [integral_mul_const, integral_complex_ofReal]
  rfl

theorem normalizedOriginalMeanBlock_height_off_conj (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    normalizedOriginalMeanBlock laws S D ((η : ℂ) * Complex.I) 1 0 =
      conj (normalizedOriginalMeanBlock laws S D ((η : ℂ) * Complex.I) 0 1) := by
  have hξ : 0 < (((η : ℂ) * Complex.I).im) := by simpa using! hη
  rw [normalizedOriginalMeanBlock_apply_integral laws S D hξ,
    normalizedOriginalMeanBlock_apply_integral laws S D hξ, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ (fun x => normalizedVertexBlock_height_off_conj _ hη))

theorem normalizedOriginalMeanBlock_mem_heightSet [Nonempty ι] (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    normalizedOriginalMeanBlock laws S D ((η : ℂ) * Complex.I) ∈ nonnegativeHeightBlockSet := by
  have h0 := normalizedOriginalMeanBlock_height_diagonal laws S D hη 0
  have h1 := normalizedOriginalMeanBlock_height_diagonal laws S D hη 1
  have hNonneg : 0 ≤ expectedRegularizedHeightTrace (originalFlatEntryMeasure laws) (varianceProfileMatrix S D) η :=
    integral_nonneg (fun x => regularizedHeightTrace_nonneg _ hη)
  refine ⟨?_, h1.trans h0.symm, normalizedOriginalMeanBlock_height_off_conj laws S D hη, ?_⟩
  · rw [h0]
    simp
  · rw [h0]
    simpa using! hNonneg

end PeriodicBands
