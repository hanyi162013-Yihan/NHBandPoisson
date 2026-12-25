module

public import NHBandPoisson.GaussianDeterminantContraction
public import NHBandPoisson.ExteriorGaussianQuarticChannel

/-! Arbitrary finite Gaussian index sets and the rank-one exterior coefficient formula. -/

@[expose] public noncomputable section

open Matrix ExteriorAlgebra MeasureTheory Module
open scoped NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

theorem integral_gaussianAffineMatrix_det_reindex {I J : Type*} [Fintype I] [Fintype J] {m : ℕ}
    (e : J ≃ I) (D : Matrix (Fin m) (Fin m) ℂ) (σ : I → ℝ≥0) (B C : I → Matrix (Fin m) (Fin m) ℂ) :
    (∫ z : I → ℂ, (gaussianAffineMatrix D B C z).det ∂Measure.pi (fun i ↦ circularGaussian (σ i))) =
      ∫ z : J → ℂ, (gaussianAffineMatrix D (B ∘ e) (C ∘ e) z).det
        ∂Measure.pi (fun j ↦ circularGaussian (σ (e j))) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) e
  have hE : MeasurePreserving E (Measure.pi (fun j : J ↦ circularGaussian (σ (e j))))
      (Measure.pi (fun i : I ↦ circularGaussian (σ i))) :=
    measurePreserving_piCongrLeft (fun i ↦ circularGaussian (σ i)) e
  let F (z : I → ℂ) := (gaussianAffineMatrix D B C z).det
  calc
    _ = ∫ z : J → ℂ, F (E z) ∂Measure.pi (fun j ↦ circularGaussian (σ (e j))) :=
      (hE.integral_comp E.measurableEmbedding F).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      unfold F gaussianAffineMatrix
      have h := (e.sum_comp (fun i ↦ (E z) i • B i + conj ((E z) i) • C i)).symm
      simp_rw [show ∀ j, E z (e j) = z j from MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : I ↦ ℂ) z] at h
      rw [h]
      rfl

theorem integral_gaussianAffineMatrix_det_eq_of_equal_contractions_fintype
    {m : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (D : Matrix (Fin m) (Fin m) ℂ) (σ : I → ℝ≥0) (τ : J → ℝ≥0)
    (B C : I → Matrix (Fin m) (Fin m) ℂ) (P Q : J → Matrix (Fin m) (Fin m) ℂ)
    (h : gaussianDeterminantContraction σ B C = gaussianDeterminantContraction τ P Q) :
    (∫ z, (gaussianAffineMatrix D B C z).det ∂Measure.pi (fun i ↦ circularGaussian (σ i))) =
      ∫ z, (gaussianAffineMatrix D P Q z).det ∂Measure.pi (fun i ↦ circularGaussian (τ i)) := by
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  rw [integral_gaussianAffineMatrix_det_reindex e,integral_gaussianAffineMatrix_det_reindex f]
  apply integral_gaussianAffineMatrix_det_eq_of_equal_contractions
  change gaussianDeterminantContraction (σ ∘ e) (B ∘ e) (C ∘ e) =
    gaussianDeterminantContraction (τ ∘ f) (P ∘ f) (Q ∘ f)
  unfold gaussianDeterminantContraction at *
  let U (i : I) := (2*(σ i:ℝ):ℂ) •
    (exteriorDeterminantMatrixAction m (B i) * exteriorDeterminantMatrixAction m (C i))
  let V (j : J) := (2*(τ j:ℝ):ℂ) •
    (exteriorDeterminantMatrixAction m (P j) * exteriorDeterminantMatrixAction m (Q j))
  change (∑ i, U (e i)) = ∑ j, V (f j)
  exact (e.sum_comp U).trans (h.trans (f.sum_comp V).symm)

theorem exteriorBilinearActionLinear_vecMulVec {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x y : Fin m → V) (u v : Fin m → ℂ) :
    exteriorBilinearActionLinear x y (vecMulVec u v) =
      ι ℂ (∑ i, u i • x i) * ι ℂ (∑ j, v j • y j) := by
  change exteriorBilinearAction (vecMulVec u v) x y = _
  unfold exteriorBilinearAction
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vecMulVec_apply,mul_smul,← Finset.smul_sum,map_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]

end NHBandPoisson
