module

public import NHBandPoisson.SchurFlagHaarIntensityDensity
public import NHBandPoisson.SchurFlagRingBlockNormalization

/-! The intrinsic Schur regression preserves a uniform energy bound in its noise.
The total squared energy of the mean is one third of the block-normalized cost. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

theorem directionLengthSq_gaussianConstraintRegression_le {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (C : Matrix I K ℂ) (hC : (C*Cᴴ).det ≠ 0) (s : I → ℂ) (x : K → ℂ) :
    directionLengthSq (x - gaussianConstraintLift C (C *ᵥ x) + gaussianConstraintLift C s) ≤
      directionLengthSq x + directionLengthSq (gaussianConstraintLift C s) := by
  let P := gaussianConstraintLift C (C *ᵥ x)
  let y := x - P
  have hY : C *ᵥ y = 0 := by
    unfold y P
    rw [Matrix.mulVec_sub,gaussianConstraintLift_right_inverse C hC,sub_self]
  have he (a : I → ℂ) : directionLengthSq (gaussianConstraintLift C a + y) =
      directionLengthSq (gaussianConstraintLift C a) + directionLengthSq y := by
    have h := directionLengthSq_mulVec_add_of_orthogonal Cᴴ ((C*Cᴴ)⁻¹ *ᵥ a) y
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h hY
  have hp : P + y = x := by unfold y; abel
  have hP := he (C *ᵥ x)
  change directionLengthSq (P + y) = _ at hP
  rw [hp] at hP
  have h₀ : 0 ≤ directionLengthSq P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change directionLengthSq (y+gaussianConstraintLift C s) ≤ _
  rw [add_comm y,he]
  linarith only [hP,h₀]

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

theorem sum_directionLengthSq_ringSchurRegressionMean
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) V r).det ≠ 0) :
    (∑ r, directionLengthSq (gaussianConstraintLift
      (schurFlagSplitConstraint (schurFlagReindexedRingSupport d) q V r) ((V*A) r))) =
      schurFlagRingSchurCost d V A / 3 := by
  let S := schurFlagReindexedRingSupport d
  let C (i : Fin L) := schurFlagRingRawBlockCovariance d V i
  let T (i : Fin L) := schurFlagRingBlockMass d V i
  let f (i : Fin L) := schurFlagRingBlockEmbedding d i
  let e (i : Fin L) := schurFlagRingActiveEmbedding d i
  let G (r : R) := directionLengthSq (gaussianConstraintLift (schurFlagSplitConstraint S q V r) ((V*A) r))
  change (∑ r, G r) = _
  rw [← d.symm.sum_comp G,Fintype.sum_prod_type,schurFlagRingSchurCost,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin W) : G (d.symm (i,j)) =
      (star ((flagActiveRows (f i)*V*A) j) ⬝ᵥ
        (((flagRestrictedRowAction (e i) V)*(flagRestrictedRowAction (e i) V)ᴴ)⁻¹ *ᵥ
          ((flagActiveRows (f i)*V*A) j))).re := by
    have hT : flagActiveRows (f i)*V*A = (V*A).submatrix (f i) id := by
      rw [Matrix.mul_assoc,flagActiveRows_mul]
    rw [hT]
    let r := f i j
    change directionLengthSq (gaussianConstraintLift (schurFlagSplitConstraint S q V r) ((V*A) r)) = _
    rw [directionLengthSq_gaussianConstraintLift _ (schurFlagSplitConstraint_gram_ne_zero S q V r (hV r)),
      schurFlagRingSplitConstraint_gram_eq,flagRestrictedRowAction_gram]
    rfl
  simp_rw [h]
  have hg := sum_schurFlagRowEnergy_eq_trace (e i) (f i) V A
  dsimp only at hg
  change _ = (Aᴴ*T i*A*(schurFlagRingBlockCovariance d V i)⁻¹).trace.re / 3
  rw [hg]
  change (Aᴴ*T i*A*(C i)⁻¹).trace.re = _
  let a : ℂˣ := Units.mk0 (1/3 : ℂ) (by norm_num)
  have hInv : (schurFlagRingBlockCovariance d V i)⁻¹ = (3 : ℂ) • (C i)⁻¹ := by
    change ((a : ℂ) • C i)⁻¹ = _
    rw [show (a : ℂ) • C i = a • C i from rfl,Matrix.inv_smul' _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (schurFlagRingRawBlockCovariance_posDef d q hW V hV i).isUnit)]
    change ((↑a⁻¹ : ℂ) • (C i)⁻¹) = _
    have ha : (↑a⁻¹ : ℂ) = 3 := by unfold a; norm_num
    rw [ha]
  rw [hInv,Matrix.mul_smul,Matrix.trace_smul]
  change _ = ((3 : ℂ) * (Aᴴ*T i*A*(C i)⁻¹).trace).re / 3
  simp [Complex.mul_re]

theorem sum_directionLengthSq_ringSchurRegression_le
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) V r).det ≠ 0)
    (x : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) :
    (∑ r, directionLengthSq (schurFlagIntrinsicRegressionMap (schurFlagReindexedRingSupport d) q (V,A) x r)) ≤
      (∑ r, directionLengthSq (x r)) + schurFlagRingSchurCost d V A / 3 := by
  rw [← sum_directionLengthSq_ringSchurRegressionMean d q hW V A hV,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  exact directionLengthSq_gaussianConstraintRegression_le _ (schurFlagSplitConstraint_gram_ne_zero
    (schurFlagReindexedRingSupport d) q V r (hV r)) _ _

end NHBandPoisson
