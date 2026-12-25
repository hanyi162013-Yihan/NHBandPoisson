module

public import PeriodicBands.OrthonormalCoordinateSubspaces
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import EllipticLaw.Appendix.TensorMoments

/-! # Rayleigh forms in ordered spectral coordinates -/

@[expose] public section
noncomputable section
open Module
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem real_spectral_coordinate_product (t : ℝ) (z : ℂ) :
    (conj z * ((t : ℂ) * z)).re = t * ‖z‖ ^ 2 := by
  have h : conj z * ((t : ℂ) * z) = (t : ℂ) * (z * conj z) := by ring
  rw [h, ← EllipticLaw.norm_sq_as_mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem symmetric_rayleigh_coordinate_sum (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    {n : ℕ} (hn : finrank ℂ E = n) (x : E) :
    Complex.re ⟪x, T x⟫ = ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map x (T x), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ← Complex.reCLM_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hT.eigenvectorBasis_apply_self_apply]
  change (((hT.eigenvalues hn i : ℂ) * ((hT.eigenvectorBasis hn).repr x i)) *
      conj ((hT.eigenvectorBasis hn).repr x i)).re = _
  rw [show (hT.eigenvalues hn i : ℂ) * ((hT.eigenvectorBasis hn).repr x i) *
      conj ((hT.eigenvectorBasis hn).repr x i) =
      conj ((hT.eigenvectorBasis hn).repr x i) * ((hT.eigenvalues hn i : ℂ) *
        ((hT.eigenvectorBasis hn).repr x i)) by ring]
  exact real_spectral_coordinate_product _ _

theorem orthonormal_repr_norm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (x : E) :
    (∑ i, ‖b.repr x i‖ ^ 2) = ‖x‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]

theorem symmetric_rayleigh_prefix_lower (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    {n : ℕ} (hn : finrank ℂ E = n) (i : Fin n) (x : E)
    (hx : ∀ j : Fin n, i < j → (hT.eigenvectorBasis hn).repr x j = 0) :
    hT.eigenvalues hn i * ‖x‖ ^ 2 ≤ Complex.re ⟪x, T x⟫ := by
  rw [symmetric_rayleigh_coordinate_sum, ← orthonormal_repr_norm_sq (hT.eigenvectorBasis hn), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hji : j ≤ i
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hji) (sq_nonneg _)
  · rw [hx j (lt_of_not_ge hji)]
    simp

theorem symmetric_rayleigh_suffix_upper (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    {n : ℕ} (hn : finrank ℂ E = n) (i : Fin n) (x : E)
    (hx : ∀ j : Fin n, j < i → (hT.eigenvectorBasis hn).repr x j = 0) :
    Complex.re ⟪x, T x⟫ ≤ hT.eigenvalues hn i * ‖x‖ ^ 2 := by
  rw [symmetric_rayleigh_coordinate_sum, ← orthonormal_repr_norm_sq (hT.eigenvectorBasis hn), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i ≤ j
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hij) (sq_nonneg _)
  · rw [hx j (lt_of_not_ge hij)]
    simp

theorem symmetric_eigenvalues_mono_of_rayleigh (A B : E →ₗ[ℂ] E)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hAB : ∀ x : E, Complex.re ⟪x, A x⟫ ≤ Complex.re ⟪x, B x⟫)
    {n : ℕ} (hn : finrank ℂ E = n) (i : Fin n) :
    hA.eigenvalues hn i ≤ hB.eigenvalues hn i := by
  obtain ⟨x, hx0, hxA, hxB⟩ := two_bases_common_coordinate_vector
    (hA.eigenvectorBasis hn) (hB.eigenvectorBasis hn) hn i
  have hLow := symmetric_rayleigh_prefix_lower A hA hn i x hxA
  have hUp := symmetric_rayleigh_suffix_upper B hB hn i x hxB
  exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hx0))).mp
    (hLow.trans ((hAB x).trans hUp))

end PeriodicBands
