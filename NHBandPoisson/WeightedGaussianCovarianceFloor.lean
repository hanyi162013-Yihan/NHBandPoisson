module

public import NHBandPoisson.RandomProfileGaussianLimit
public import Mathlib.Analysis.Matrix.PosDef

/-! Unit-normalized weight rows preserve a positive spectral lower
bound for the reference covariance, uniformly in the number of blocks. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem exists_posSemidef_sub_smul_one_of_posDef [Nonempty I] {K : Matrix I I ℝ} (hK : K.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (K - c • 1).PosSemidef := by
  let e := hK.isHermitian.eigenvalues
  obtain ⟨i, _, hMin⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  let c := e i
  let U := hK.isHermitian.eigenvectorUnitary
  let C := conjStarAlgAut ℝ (Matrix I I ℝ) U
  have hD : (Matrix.diagonal (fun j ↦ e j - c)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro j
    exact sub_nonneg.mpr (hMin j (Finset.mem_univ j))
  have hDiag : K = C (Matrix.diagonal e) := by
    simpa only [C, U, e, RCLike.ofReal_real_eq_id, Function.id_comp] using hK.isHermitian.spectral_theorem
  have hI : C (c • (1 : Matrix I I ℝ)) = c • 1 := by rw [map_smul, map_one]
  have hEq : K - c • 1 = C (Matrix.diagonal (fun j ↦ e j - c)) := by
    rw [← show Matrix.diagonal e - c • (1 : Matrix I I ℝ) = Matrix.diagonal (fun j ↦ e j - c) by
      ext j l
      by_cases h : j = l <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]]
    rw [map_sub, hI, ← hDiag]
  refine ⟨c, hK.eigenvalues_pos i, ?_⟩
  rw [hEq, show C (Matrix.diagonal (fun j ↦ e j - c)) =
    (U : Matrix I I ℝ) * Matrix.diagonal (fun j ↦ e j - c) * star (U : Matrix I I ℝ) from
      conjStarAlgAut_apply _ _]
  exact (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr hD

theorem posSemidef_profileGaussianCovariance_sub_smul_one {J : Type*} [Fintype J]
    {K : Matrix I I ℝ} (hK : K.PosSemidef) {c : ℝ} (hc : (K - c • 1).PosSemidef)
    (w : I → J → ℝ) (hw : ∀ i, (∑ j, (w i j) ^ 2) = 1) :
    ((profileGaussianCovariance K hK w).val - c • 1).PosSemidef := by
  have h := hc.hadamard (posSemidef_powerWeightGram w)
  have he : (profileGaussianCovariance K hK w).val - c • 1 = (K - c • 1) ⊙ powerWeightGram w := by
    ext i j
    change K i j * (∑ b, w i b * w j b) - c * (1 : Matrix I I ℝ) i j =
      (K i j - c * (1 : Matrix I I ℝ) i j) * (∑ b, w i b * w j b)
    by_cases hij : i = j
    · subst j
      simp only [Matrix.one_apply, ite_true, mul_one, ← pow_two, hw]
    · simp only [Matrix.one_apply, ite_eq_right hij, mul_zero, sub_zero]
  rwa [he]

def covarianceWithFloor (c : ℝ) : Set (GaussianCovarianceCone I) :=
  {K | (K.val - c • 1).PosSemidef}

theorem isClosed_covarianceWithFloor (c : ℝ) : IsClosed (covarianceWithFloor (I := I) c) :=
  Matrix.posSemidef_is_closed.preimage (continuous_subtype_val.sub continuous_const)

theorem posDef_of_mem_covarianceWithFloor {c : ℝ} (hc : 0 < c)
    {K : GaussianCovarianceCone I} (hK : K ∈ covarianceWithFloor c) : K.val.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨K.property.isHermitian, fun v hv ↦ ?_⟩
  have h : (K.val - c • 1).PosSemidef := hK
  have hQ := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hQ
  have hPos : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hh
      exact hv (funext hh)
    change 0 < ∑ j, v j * v j
    simp only [← pow_two]
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
  rw [star_trivial]
  exact (mul_pos hc hPos).trans_le (sub_nonneg.mp hQ)

end NHBandPoisson
