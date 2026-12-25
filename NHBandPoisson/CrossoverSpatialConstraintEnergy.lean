module

public import NHBandPoisson.CrossoverSpatialPinEnergy
public import NHBandPoisson.SchurFlagRingSpatialConstraintDensity
public import NHBandPoisson.SchurFlagRingDuality

/-! The source dependence of the spatial Gaussian pin density is exactly
the exponential weight used in the physical residual estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped NNReal ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "F" => Fin k
local notation "J" => Fin L
local notation "M" => Matrix F F ℂ

theorem schurFlagBlockProjection_eq_ringBlockRows (d : R ≃ Site W L) (i : J) :
    schurFlagBlockProjection (fun r : R => (d r).1) i =
      (flagActiveRows (schurFlagRingBlockEmbedding d i))ᴴ * flagActiveRows (schurFlagRingBlockEmbedding d i) := by
  rw [conjTranspose_mul_flagActiveRows]
  unfold schurFlagBlockProjection
  congr 1
  funext r
  have hr : r ∈ Set.range (schurFlagRingBlockEmbedding d i) ↔ (d r).1 = i := by
    constructor
    · rintro ⟨j, rfl⟩
      change (d (d.symm (i, j))).1 = i
      rw [d.apply_symm_apply]
    · intro h
      refine ⟨(d r).2, d.injective ?_⟩
      change d (d.symm (i, (d r).2)) = d r
      rw [d.apply_symm_apply, ← h]
  simp only [hr]

set_option maxHeartbeats 2800000 in
theorem schurFlagRingSpatialConstraintDensity_eq_zero_mul_exp_meanCost
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (Q : Matrix R F ℂ) (a : J → M)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) Q r).det ≠ 0) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let E (i : J) := schurFlagBlockProjection (fun r : R => (d r).1) i
    let Λ := schurFlagRingNormalizedProjection d
    schurFlagRingSpatialConstraintDensity d q σ Q a =
      schurFlagRingSpatialConstraintDensity d q σ Q 0 *
        ENNReal.ofReal (Real.exp (-(W : ℝ) * ginibreSpatialMeanCost E Λ Q a)) := by
  intro σ E Λ
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hσ : 0 < σ := by unfold σ; positivity
  let C := schurFlagRingRawBlockCovariance d Q
  let H := schurFlagRingBlockMass d Q
  let c (i : J) := (2 * Real.pi * (σ : ℝ))⁻¹ ^ (k * W) / (C i).det.re ^ W
  let A (i : J) := ((a i)ᴴ * H i * a i * (flagConstraintCovariance (Λ i) Q)⁻¹).trace.re
  have hMass (i : J) : Qᴴ * E i * Q = H i := by
    unfold E H schurFlagRingBlockMass flagConstraintCovariance
    rw [schurFlagBlockProjection_eq_ringBlockRows]
  have hTrace (i : J) : A i = 3 * ((a i)ᴴ * H i * a i * (C i)⁻¹).trace.re := by
    have hC := schurFlagRingRawBlockCovariance_posDef d q hW Q hQ i
    change (flagConstraintCovariance (schurFlagRingActiveProjection d i) Q).PosDef at hC
    unfold A Λ schurFlagRingNormalizedProjection
    rw [flagConstraintCovariance_inv_oneThird _ _ hC, Matrix.mul_smul, Matrix.trace_smul]
    change ((3 : ℂ) * ((a i)ᴴ * H i * a i * (C i)⁻¹).trace).re = _
    simp [Complex.mul_re]
  have hScale (x : ℝ) : -x / (2 * (σ : ℝ)) = -(W : ℝ) * (3 * x) := by
    change -x / (2 * (6 * (W : ℝ))⁻¹) = _
    field_simp
    <;> ring
  have hSource (i : J) :
      -((a i)ᴴ * H i * a i * (C i)⁻¹).trace.re / (2 * (σ : ℝ)) = -(W : ℝ) * A i := by
    rw [hTrace, hScale]
  have hZero : schurFlagRingSpatialConstraintDensity d q σ Q 0 = ∏ i : J, ENNReal.ofReal (c i) := by
    rw [schurFlagRingSpatialConstraintDensity_eq_blockTrace d q hW Q 0 hσ hQ]
    apply Finset.prod_congr rfl
    intro i _
    simp [c, C]
  rw [schurFlagRingSpatialConstraintDensity_eq_blockTrace d q hW Q a hσ hQ, hZero]
  change (∏ i : J, ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ ^ (k * W) *
    Real.exp (-((a i)ᴴ * H i * a i * (C i)⁻¹).trace.re / (2 * (σ : ℝ))) / (C i).det.re ^ W)) = _
  simp_rw [hSource]
  have hTerm (i : J) :
      ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ ^ (k * W) * Real.exp (-(W : ℝ) * A i) /
        (C i).det.re ^ W) = ENNReal.ofReal (Real.exp (-(W : ℝ) * A i)) * ENNReal.ofReal (c i) := by
    rw [mul_comm _ (Real.exp _), mul_div_assoc, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp_rw [hTerm]
  rw [Finset.prod_mul_distrib]
  change (∏ i : J, ENNReal.ofReal (Real.exp (-(W : ℝ) * A i))) * (∏ i : J, ENNReal.ofReal (c i)) = _
  rw [mul_comm]
  congr 1
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum]
  simp only [ginibreSpatialMeanCost, hMass, A]

end NHBandPoisson
