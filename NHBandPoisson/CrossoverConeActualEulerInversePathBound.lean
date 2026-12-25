module

public import NHBandPoisson.CrossoverCholeskyRebasedExtension
public import NHBandPoisson.GinibreFramePrefixRecursion

/-! The inverse of a triangular row extension grows linearly in the
previous inverse and the new shear. This is the deterministic estimate
needed to close a fourth-moment induction. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k × Fin 2))

private theorem norm_ginibreFrameRow_inverse_additive {k : ℕ} (B : M[k]ˣ)
    (b : ℝ) (η : Fin k → ℂ) :
    ‖(ginibreFrameRow B b η)⁻¹‖ ≤ ‖(B⁻¹ : M[k]ˣ).val‖ + Real.exp |b| * (1 + ‖η‖) := by
  have hExp : ‖(Real.exp (-b) : ℂ)‖ ≤ Real.exp |b| := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (neg_le_abs b)
  have hInv := norm_nonneg (B⁻¹ : M[k]ˣ).val
  have hNon := mul_nonneg (Real.exp_nonneg |b|) (norm_nonneg η)
  rw [ginibreFrameRow_inverse]
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact (Matrix.norm_entry_le_entrywise_sup_norm (B⁻¹ : M[k]ˣ).val).trans
      (le_add_of_nonneg_right (by positivity))
  · simp only [ginibreFrameRow,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,norm_zero]
    positivity
  · have hCancel : (-((Real.exp (-b) : ℂ) • (η ᵥ* B.val))) ᵥ* (B⁻¹ : M[k]ˣ).val =
        -((Real.exp (-b) : ℂ) • η) := by
      rw [neg_vecMul,smul_vecMul,vecMul_vecMul,Units.mul_inv,vecMul_one]
    change ‖((-((Real.exp (-b) : ℂ) • (η ᵥ* B.val))) ᵥ* (B⁻¹ : M[k]ˣ).val) j‖ ≤ _
    rw [hCancel,Pi.neg_apply,norm_neg,Pi.smul_apply,smul_eq_mul,norm_mul]
    calc
      _ ≤ Real.exp |b| * ‖η‖ :=
        mul_le_mul hExp (norm_le_pi_norm η j) (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by linarith [Real.exp_nonneg |b|]
  · have h : i = j := Subsingleton.elim _ _
    subst j
    simp only [ginibreFrameRow,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one]
    exact hExp.trans (by linarith)

def crossoverCholeskyInverseWeightPath (k : ℕ) (x : X[k]) : C(unitInterval,Fin k → Fin k → ℂ) :=
  (crossoverTriangularShearWeightPath k (x,0)).2

theorem crossoverCholeskyInverseWeightPath_apply (k : ℕ) (x : X[k]) (t : unitInterval) :
    crossoverCholeskyInverseWeightPath k x t = ((crossoverPositiveShearPathWeight k (x,t))⁻¹ : M[k]) := by
  change crossoverTriangularShearWeight k ((x,(0:P)),t) = _
  simp only [crossoverTriangularShearWeight,ContinuousMap.zero_apply,Real.exp_zero,Complex.ofReal_one,one_smul]

theorem continuous_crossoverCholeskyInverseWeightPath (k : ℕ) :
    Continuous (crossoverCholeskyInverseWeightPath k) := by
  exact (continuous_crossoverTriangularShearWeightPath k).snd.comp (continuous_id.prodMk continuous_const)

private theorem norm_crossoverConjugateShearPath_eval_le (k : ℕ) (z : V[k]) (t : unitInterval) :
    ‖crossoverConjugateShearPath z t‖ ≤ 2 * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖star (Complex.mk ((z t) (i,0)) ((z t) (i,1)))‖ ≤ _
  rw [norm_star]
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.mk ((z t) (i,0)) ((z t) (i,1)))
  refine h.trans ?_
  change |(z t) (i,0)| + |(z t) (i,1)| ≤ _
  have hCoord (j : Fin 2) : |(z t) (i,j)| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (z t) (i,j)).trans (z.norm_coe_le_norm t)
  linarith [hCoord 0,hCoord 1]

theorem norm_crossoverCholeskyInverseWeightPath_extend_le (k : ℕ) (x : X[k]) (b : P) (z : V[k])
    (hx : ∀ t,crossoverPositiveShearPathWeight k (x,t) = x.2 t) :
    ‖crossoverCholeskyInverseWeightPath (k+1) (crossoverQuadraticStateExtend k ((x,b),z))‖ ≤
      ‖crossoverCholeskyInverseWeightPath k x‖ + Real.exp ‖b‖ * (1 + 2 * ‖z‖) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let e : Fin k ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv
  let y := crossoverQuadraticStateExtend k ((x,b),z)
  let A := crossoverPositiveShearPathWeight (k+1) (y,t)
  let η := crossoverConjugateShearPath z t
  have hUnit : IsUnit (crossoverPositiveShearPathWeight k (x,t)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_det_crossoverPositiveShearPathWeight k (x,t)
  let B := hUnit.unit
  have hB : (B : M[k]) = x.2 t := hUnit.unit_spec.trans (hx t)
  have hA : A.submatrix e e = ginibreFrameRow B (b t) η := by
    change (crossoverPositiveShearPathWeight (k+1) (y,t)).submatrix e e = _
    rw [crossoverPositiveShearPathWeight_extend_fixed k x b z t (hx t)]
    exact crossoverTriangularExtendPath_submatrix k (x.2,b,crossoverConjugateShearPath z) t B hB.symm
  have hAi : A⁻¹.submatrix e e = (ginibreFrameRow B (b t) η)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hA,Matrix.submatrix_mul_equiv,
      Matrix.mul_nonsing_inv _ (isUnit_det_crossoverPositiveShearPathWeight (k+1) (y,t)),
      Matrix.submatrix_one_equiv]
  have hNorm : ‖A⁻¹‖ ≤ ‖(ginibreFrameRow B (b t) η)⁻¹‖ := by
    apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    change ‖(A⁻¹.submatrix e e) i j‖ ≤ _
    rw [hAi]
    exact Matrix.norm_entry_le_entrywise_sup_norm _
  rw [crossoverCholeskyInverseWeightPath_apply]
  change ‖A⁻¹‖ ≤ _
  apply hNorm.trans ((norm_ginibreFrameRow_inverse_additive B (b t) η).trans ?_)
  apply add_le_add
  · rw [Matrix.coe_units_inv,hB,← hx t,← crossoverCholeskyInverseWeightPath_apply]
    exact (crossoverCholeskyInverseWeightPath k x).norm_coe_le_norm t
  · apply mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (by positivity) (Real.exp_nonneg _)
    · simpa only [← Real.norm_eq_abs] using b.norm_coe_le_norm t
    · exact add_le_add_right (norm_crossoverConjugateShearPath_eval_le k z t) _

theorem norm_crossoverTriangularShearWeight_le_inverseWeightPath (k : ℕ) (x : X[k]) (b : P)
    (t : unitInterval) :
    ‖crossoverTriangularShearWeight k ((x,b),t)‖ ≤ Real.exp ‖b‖ * ‖crossoverCholeskyInverseWeightPath k x‖ := by
  rw [crossoverTriangularShearWeight,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (norm_nonneg _) (Real.exp_nonneg _)
  · exact (le_abs_self _).trans (by simpa only [← Real.norm_eq_abs] using b.norm_coe_le_norm t)
  · rw [← crossoverCholeskyInverseWeightPath_apply]
    exact (crossoverCholeskyInverseWeightPath k x).norm_coe_le_norm t

end NHBandPoisson
