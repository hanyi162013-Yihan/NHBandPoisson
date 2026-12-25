module

public import NHBandPoisson.SchurFlagRingBlockTrace

/-! Spatial pin targets constant on each physical row block have an exact
Gaussian density given by the corresponding blockwise spectral matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
local notation "A" => Matrix (Fin k) (Fin k) ℂ
variable (d : (Fin k ⊕ Fin m) ≃ Site W L)
variable (q : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d

def schurFlagRingSpatialConstraintDensity (σ : ℝ≥0) (Q : V) (a : Fin L → A) : ℝ≥0∞ :=
  ∏ r : R, gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q Q r)
    ((Q * a (d r).1) r)

set_option maxHeartbeats 1800000 in
theorem schurFlagRingSpatialConstraintDensity_eq_blockTrace
    (hW : 0 < W) (Q : V) (a : Fin L → A) {σ : ℝ≥0} (hσ : 0 < σ)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r).det ≠ 0) :
    schurFlagRingSpatialConstraintDensity d q σ Q a =
      ∏ i : Fin L,
        ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ ^ (k*W) *
          Real.exp (-((a i)ᴴ * schurFlagRingBlockMass d Q i * a i *
            (schurFlagRingRawBlockCovariance d Q i)⁻¹).trace.re /
            (2 * (σ : ℝ))) / (schurFlagRingRawBlockCovariance d Q i).det.re ^ W) := by
  let f (i : Fin L) := schurFlagRingBlockEmbedding d i
  let e (i : Fin L) := schurFlagRingActiveEmbedding d i
  let J (r : R) := gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q Q r) ((Q * a (d r).1) r)
  change (∏ r : R, J r) = _
  rw [← d.symm.prod_comp J, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have hG (j : Fin W) :
      J (d.symm (i,j)) = gaussianConstraintRowDensity σ (flagRestrictedRowAction (e i) Q)
        ((flagActiveRows (f i) * Q * a i) j) := by
    have hT : (flagActiveRows (f i) * Q * a i) = (Q * a i).submatrix (f i) id := by
      rw [Matrix.mul_assoc, flagActiveRows_mul]
    rw [hT]
    have hf : d (f i j) = (i,j) := d.apply_symm_apply (i,j)
    change gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q Q (f i j))
      ((Q * a (d (f i j)).1) (f i j)) =
      gaussianConstraintRowDensity σ (flagRestrictedRowAction (e i) Q) ((Q * a i) (f i j))
    rw [hf]
    unfold gaussianConstraintRowDensity
    rw [schurFlagRingSplitConstraint_gram_eq d q Q i j, flagRestrictedRowAction_gram (e i) Q]
    rfl
  simp_rw [hG]
  have h := prod_gaussianConstraintRowDensity_eq_trace hσ (e i) (f i) Q (a i)
    (schurFlagRingRawBlockCovariance_posDef d q hW Q hQ i)
  simpa only [Fintype.card_fin, schurFlagRingBlockMass, schurFlagRingRawBlockCovariance, e, f] using h

end NHBandPoisson
