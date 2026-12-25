module

public import NHBandPoisson.StandardGaussianQuadraticLaplace
public import NHBandPoisson.RectangularGaussianMatrixLaw
public import Mathlib.Analysis.Matrix.PosDef

/-! Orthogonal coordinates diagonalize a positive semidefinite Gaussian
quadratic form and give a product of the one-dimensional Laplace factors. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2600000 in
theorem integral_stdGaussian_exp_neg_quadratic_eq_eigenvalue_product {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (∫ x : EuclideanSpace ℝ I, Real.exp (-(x ⬝ᵥ A *ᵥ x)) ∂stdGaussian (EuclideanSpace ℝ I)) =
      ∏ j, (Real.sqrt (1 + 2 * hA.isHermitian.eigenvalues j))⁻¹ := by
  let E := EuclideanSpace ℝ I
  let e := hA.isHermitian.eigenvectorBasis
  let d := hA.isHermitian.eigenvalues
  let L := rectangularEuclideanLinear A
  let T (z : I → ℝ) : E := ∑ j, z j • e j
  have hL j : L (e j) = d j • e j := by
    ext k
    exact congrFun (hA.isHermitian.mulVec_eigenvectorBasis j) k
  have hT : Measurable T := (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const).measurable
  have hG : Measurable (fun v : E ↦ Real.exp (-⟪v, L v⟫)) := by fun_prop
  have hForm (v : E) : ⟪v, L v⟫ = v ⬝ᵥ A *ᵥ v := by
    exact Matrix.inner_toEuclideanCLM A v v
  have hCoord (z : I → ℝ) (j : I) : ⟪T z, e j⟫ = z j := by
    have hRep : T z = e.repr.symm (WithLp.toLp 2 z) := e.sum_repr_symm _
    rw [real_inner_comm, ← e.repr_apply_apply, hRep, e.repr.apply_symm_apply]
  have hQuadratic (z : I → ℝ) : ⟪T z, L (T z)⟫ = ∑ j, d j * (z j) ^ 2 := by
    have hExpand : L (T z) = ∑ j, (z j * d j) • e j := by
      unfold T
      rw [map_sum]
      simp_rw [map_smul, hL, smul_smul]
    rw [hExpand, inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right, hCoord]
    ring
  have hExp (z : I → ℝ) : Real.exp (-⟪T z, L (T z)⟫) =
      ∏ j, Real.exp (-(d j * (z j) ^ 2)) := by
    rw [hQuadratic, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [← hForm]
  rw [show stdGaussian E = (Measure.pi (fun _ : I ↦ gaussianReal 0 1)).map T from
    stdGaussian_eq_map_pi_orthonormalBasis e, integral_map hT.aemeasurable hG.aestronglyMeasurable]
  simp_rw [hExp]
  rw [integral_fintype_prod_eq_prod (fun j (t : ℝ) ↦ Real.exp (-(d j * t ^ 2)))]
  apply Finset.prod_congr rfl
  intro j _
  exact integral_gaussianReal_standard_exp_neg_mul_sq (hA.eigenvalues_nonneg j)

end NHBandPoisson
