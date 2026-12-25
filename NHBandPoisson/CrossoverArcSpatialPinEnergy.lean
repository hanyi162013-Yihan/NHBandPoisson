module

public import NHBandPoisson.CrossoverArcSchurPinTransport

/-! The spatial pin contributes the exponential of the squared
minimal-norm Gaussian lift to the centered frame density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem gaussianConstraintRowDensity_eq_center_mul_liftEnergy
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (σ : ℝ≥0) (C : Matrix I J ℂ) (hC : (C*Cᴴ).det≠0) (s : I→ℂ) :
    gaussianConstraintRowDensity σ C s =
      gaussianConstraintRowDensity σ C 0*
        ENNReal.ofReal (Real.exp (-directionLengthSq (gaussianConstraintLift C s)/(2*(σ:ℝ)))) := by
  rw [directionLengthSq_gaussianConstraintLift C hC]
  unfold gaussianConstraintRowDensity
  simp only [Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re,neg_zero,zero_div,
    Real.exp_zero,mul_one,mul_comm (ENNReal.ofReal (_ / _))]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "γ" => ((6*(((1+k:ℕ):ℝ≥0)))⁻¹)

def crossoverArcSchurSpatialPinEnergy (a : R→ℂ) (u : U) : ℝ :=
  ∑ i : R,directionLengthSq
    (gaussianConstraintLift (schurFlagSplitConstraint S q (schurFlagUnitaryColumns u) i)
      (a i • (schurFlagUnitaryColumns u) i))

theorem crossoverArcSchurSpatialPinEnergy_nonneg (a : R→ℂ) (u : U) :
    0≤crossoverArcSchurSpatialPinEnergy d q a u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem crossoverArcSchurSpatialPinDensity_eq_center_mul_exp
    (a : R→ℂ) (u : U)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    crossoverArcSchurSpatialPinDensity d q γ a u=
      crossoverRankOnePinConstraint d q 0 u*
        ENNReal.ofReal (Real.exp (-crossoverArcSchurSpatialPinEnergy d q a u/(2*(γ:ℝ)))) := by
  rw [← crossoverArcSchurSpatialPinDensity_const]
  unfold crossoverArcSchurSpatialPinDensity crossoverArcSchurSpatialPinEnergy
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let C (i : R) := schurFlagSplitConstraint S q Q i
  let E (i : R) := directionLengthSq (gaussianConstraintLift (C i) (a i • Q i))
  have h (i : R) :
      gaussianConstraintRowDensity γ (C i) (a i • Q i)=
        gaussianConstraintRowDensity γ (C i) 0*ENNReal.ofReal (Real.exp (-E i/(2*(γ:ℝ)))) :=
    gaussianConstraintRowDensity_eq_center_mul_liftEnergy γ (C i)
      (schurFlagSplitConstraint_gram_ne_zero S q Q i (hu i)) _
  have hE : (∑ i : R,-E i/(2*(γ:ℝ)))=-(∑ i : R,E i)/(2*(γ:ℝ)) := by
    simp only [div_eq_mul_inv,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul]
  change (∏ i : R,gaussianConstraintRowDensity γ (C i) (a i • Q i))=
    (∏ i : R,gaussianConstraintRowDensity γ (C i) ((0:ℂ) • Q i))*
      ENNReal.ofReal (Real.exp (-(∑ i : R,E i)/(2*(γ:ℝ))))
  simp only [zero_smul]
  calc
    _ = ∏ i : R,gaussianConstraintRowDensity γ (C i) 0*
        ENNReal.ofReal (Real.exp (-E i/(2*(γ:ℝ)))) :=
      Finset.prod_congr rfl fun i _ ↦ h i
    _ = _ := by
      rw [Finset.prod_mul_distrib,← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
        ← Real.exp_sum,hE]

theorem crossoverArcSchurSpatialPinDensity_le_center (a : R→ℂ) (u : U)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    crossoverArcSchurSpatialPinDensity d q γ a u≤crossoverRankOnePinConstraint d q 0 u := by
  rw [crossoverArcSchurSpatialPinDensity_eq_center_mul_exp d q a u hu]
  have hE : ENNReal.ofReal (Real.exp (-crossoverArcSchurSpatialPinEnergy d q a u/(2*(γ:ℝ))))≤1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff (by norm_num)]
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (crossoverArcSchurSpatialPinEnergy_nonneg d q a u)) (by positivity)
  exact (mul_le_mul' le_rfl hE).trans_eq (mul_one _)

end NHBandPoisson
