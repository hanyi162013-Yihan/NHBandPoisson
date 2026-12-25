module

public import NHBandPoisson.RevisedCoreGaussianSymmetry
public import Mathlib.Analysis.RCLike.Extend

/-! The conditional distribution depends only on the two local Gram
matrices. This argument also covers singular local restrictions without
choosing orthonormal completions on their null spaces. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem revisedCore_dual_form (L : StrongDual ℝ (J → ℂ)) :
    ∃ a : J → ℂ, ∀ x, L x = (gaussianRowAction a x).re := by
  classical
  let f : StrongDual ℂ (J → ℂ) := L.extendRCLike
  refine ⟨fun i ↦ f (Pi.single i 1), fun x ↦ ?_⟩
  have he : (∑ i, x i • Pi.single i (1:ℂ)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have h : f x = gaussianRowAction (fun i ↦ f (Pi.single i 1)) x := by
    conv_lhs => rw [← he,map_sum]
    simp only [gaussianRowAction,map_smul,smul_eq_mul,mul_comm]
  rw [← h]
  exact (StrongDual.re_extendRCLike_apply (𝕜:=ℂ) L x).symm

theorem revisedCore_norm_gram (A : Matrix I J ℂ) (v : J → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  have he (u : I → ℂ) : (∑ i, ‖u i‖ ^ 2) = (star u ⬝ᵥ u).re := by
    rw [dotProduct_comm]
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re (sum_mul_conj_eq_norm_sq u).symm)
  rw [he,Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem revisedCore_gaussian_gram (σ : ℝ≥0) (A B : Matrix I J ℂ)
    (h : Aᴴ * A = Bᴴ * B) :
    (Measure.pi fun _ : I ↦ circularGaussian σ).map (fun x ↦ x ᵥ* A) =
      (Measure.pi fun _ : I ↦ circularGaussian σ).map (fun x ↦ x ᵥ* B) := by
  have he (C : Matrix I J ℂ) (x : I → ℂ) (a : J → ℂ) :
      gaussianRowAction a (x ᵥ* C) = gaussianRowAction (C *ᵥ a) x := by
    change a ⬝ᵥ (x ᵥ* C) = (C *ᵥ a) ⬝ᵥ x
    rw [dotProduct_comm,← Matrix.dotProduct_mulVec,dotProduct_comm]
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨a,ha⟩ := revisedCore_dual_form L
  have hn : (∑ i, ‖(A *ᵥ a) i‖ ^ 2) = ∑ i, ‖(B *ᵥ a) i‖ ^ 2 := by
    rw [revisedCore_norm_gram,revisedCore_norm_gram,h]
  have hm (C : Matrix I J ℂ) : Measurable (fun x ↦ x ᵥ* C) :=
    (continuous_id.matrix_vecMul continuous_const).measurable
  rw [charFunDual_apply,charFunDual_apply,
    integral_map (hm A).aemeasurable (by fun_prop : AEStronglyMeasurable _ _),
    integral_map (hm B).aemeasurable (by fun_prop : AEStronglyMeasurable _ _)]
  simp_rw [ha,he,integral_exp_re_gaussianRowAction,hn]

variable {W : ℕ}
local notation "R" => Site W 2

/-- The active two blocks of each Gaussian end row. -/
def revisedCoreEndLaw (W : ℕ) : Measure (BandMatrix W 2) :=
  circularGaussianRowArrayLaw (Site W 2) (Site W 2) (6*(W:ℝ≥0))⁻¹

instance (W : ℕ) : IsProbabilityMeasure (revisedCoreEndLaw W) := by
  unfold revisedCoreEndLaw
  infer_instance

/-- Restrict the end rows to the interior solution space. -/
def revisedCoreRestrict (V : Fin 2 → BandMatrix W 2) (X : BandMatrix W 2) : BandMatrix W 2 :=
  Matrix.of fun i ↦ X i ᵥ* V i.1

theorem revisedCore_restrict_preserving (V : Fin 2 → BandMatrix W 2)
    (d : Fin 2 → R → ℂ)
    (h : ∀ b, (V b)ᴴ * V b = (Matrix.diagonal (d b))ᴴ * Matrix.diagonal (d b)) :
    MeasurePreserving (revisedCoreRestrict V) (revisedCoreEndLaw W)
      (revisedCoreGaussianLaw d) := by
  let σ := (6*(W:ℝ≥0))⁻¹
  let μ := Measure.pi (fun _ : R ↦ circularGaussian σ)
  let B (i : R) := Matrix.diagonal (d i.1)
  let ν (i : R) := μ.map (fun x ↦ x ᵥ* B i)
  have hm (C : BandMatrix W 2) : Measurable (fun x ↦ x ᵥ* C) :=
    (continuous_id.matrix_vecMul continuous_const).measurable
  have hν (i : R) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hm (B i)).aemeasurable).mpr inferInstance
  have h₁ (i : R) : MeasurePreserving (fun x ↦ x ᵥ* V i.1) μ (ν i) :=
    ⟨hm _,revisedCore_gaussian_gram σ _ _ (h i.1)⟩
  have h₂ (i : R) : MeasurePreserving (fun x ↦ x ᵥ* B i) μ (ν i) := ⟨hm _,rfl⟩
  let ξ : Measure (BandMatrix W 2) := Measure.pi ν
  have hu : MeasurePreserving (revisedCoreRestrict V) (revisedCoreEndLaw W) ξ :=
    measurePreserving_pi (fun _ ↦ μ) ν h₁
  have hv : MeasurePreserving (revisedCoreScaleMatrix d) (revisedCoreEndLaw W) ξ := by
    have hv' : MeasurePreserving (fun X : BandMatrix W 2 ↦ Matrix.of fun i ↦ X i ᵥ* B i)
        (revisedCoreEndLaw W) ξ := measurePreserving_pi (fun _ ↦ μ) ν h₂
    convert hv' using 1
    funext X
    ext i j
    simp [revisedCoreScaleMatrix,B,Matrix.vecMul_diagonal,mul_comm]
  refine ⟨hu.measurable, hu.map_eq.trans ?_⟩
  exact hv.map_eq.symm.trans (revisedCore_scale_preserving d).map_eq

theorem revisedCore_restricted_lower (hW : 0 < W) (V : Fin 2 → BandMatrix W 2)
    (d : Fin 2 → R → ℂ) (hd : ∀ b j, ‖d b j‖ ≤ 1)
    (h : ∀ b, (V b)ᴴ * V b = (Matrix.diagonal (d b))ᴴ * Matrix.diagonal (d b))
    (hdet : ∀ᵐ X ∂revisedCoreEndLaw W, (revisedCoreRestrict V X).det ≠ 0)
    (P : Matrix I R ℂ) :
    ENNReal.ofReal (Real.sqrt (matrixSquareMass P)) * ENNReal.ofReal ((W:ℝ)/16) ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ X,
        ENNReal.ofReal ‖revisedCoreImage P i (revisedCoreRestrict V X)⁻¹‖ ∂revisedCoreEndLaw W := by
  have hp := revisedCore_restrict_preserving V d h
  have hdet' : ∀ᵐ M ∂revisedCoreGaussianLaw d, M.det ≠ 0 := by
    have hm : MeasurableSet {M : BandMatrix W 2 | M.det ≠ 0} :=
      (isOpen_ne_fun continuous_id.matrix_det continuous_const).measurableSet
    rw [← hp.map_eq]
    exact (ae_map_iff hp.measurable.aemeasurable hm).mpr hdet
  refine (revisedCore_gaussian_lower hW d hd hdet' P).trans_eq ?_
  apply congrArg (ENNReal.ofReal 8 * ·)
  exact Finset.sum_congr rfl fun i _ ↦ (hp.lintegral_comp
    (((continuous_revisedCoreImage P i).measurable.comp measurable_complexMatrixInverse).norm.ennreal_ofReal)).symm

end NHBandPoisson
