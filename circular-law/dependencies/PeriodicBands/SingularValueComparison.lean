module

public import PeriodicBands.SpectralRayleighCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Singular values decrease under pointwise norm domination

The proof uses the ordered spectral bases and their common coordinate
vector. It supplies the variational comparison needed for row deletion.
-/

@[expose] public section
noncomputable section
open Module
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem adjoint_self_rayleigh_eq_norm_sq (T : E →ₗ[ℂ] F) (x : E) :
    Complex.re ⟪x, (T.adjoint ∘ₗ T) x⟫ = ‖T x‖ ^ 2 := by
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem singular_values_mono_of_norm (S : E →ₗ[ℂ] F) (T : E →ₗ[ℂ] G)
    (hST : ∀ x, ‖S x‖ ≤ ‖T x‖) (i : ℕ) : S.singularValues i ≤ T.singularValues i := by
  by_cases hi : finrank ℂ E ≤ i
  · rw [S.singularValues_of_finrank_le hi, T.singularValues_of_finrank_le hi]
  · have hi' : i < finrank ℂ E := lt_of_not_ge hi
    rw [S.singularValues_of_lt rfl hi', T.singularValues_of_lt rfl hi']
    apply Real.sqrt_le_sqrt
    apply symmetric_eigenvalues_mono_of_rayleigh _ _
      S.isSymmetric_adjoint_comp_self T.isSymmetric_adjoint_comp_self
    intro x
    rw [adjoint_self_rayleigh_eq_norm_sq, adjoint_self_rayleigh_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hST x) 2

def euclideanCoordinateRestriction {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι ↪ κ) :
    EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i => x (r i))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

theorem euclidean_coordinate_restriction_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι ↪ κ) (x : EuclideanSpace ℂ κ) : ‖euclideanCoordinateRestriction r x‖ ≤ ‖x‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖x (r i)‖ ^ 2) ≤ ∑ j, ‖x j‖ ^ 2
  rw [← Finset.sum_image (f := fun j => ‖x j‖ ^ 2)
    (by intro a _ b _ h; exact r.injective h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)

theorem singular_values_coordinate_restriction_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι ↪ κ) (T : E →ₗ[ℂ] EuclideanSpace ℂ κ) (i : ℕ) :
    ((euclideanCoordinateRestriction r) ∘ₗ T).singularValues i ≤ T.singularValues i :=
  singular_values_mono_of_norm _ _ (fun x => euclidean_coordinate_restriction_norm_le r (T x)) i

end PeriodicBands
