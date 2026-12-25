module

public import NHBandPoisson.RingDiscreteMassAutocovariance
public import NHBandPoisson.CriticalRingFourierHalfOrderDivergence

/-! The finite mean square mass increment is twice the covariance
drop, and hence a nonnegative weighted sum of the signed Fourier powers. -/

@[expose] public noncomputable section

open AddCircle MeasureTheory Set

namespace NHBandPoisson

theorem ae_ringWindowPhysicalBlockMassProbability_abs_sub_one_le_length
    (W L : ℕ) [NeZero L] (left : Bool) (U : Set ℂ) :
    ∀ᵐ x ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ)),
      ∀ j, |x j-1| ≤ (L:ℝ) := by
  let μ := (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))
  have h : ∀ᵐ x ∂μ, ∀ b : Fin L, ‖blockMassVectorFourierCoordinate (b.val:ℤ) x‖ ≤ 1 :=
    ae_all_iff.mpr fun b ↦ ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one W L left U (b.val:ℤ)
  filter_upwards [h] with x hx j
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hSum : (∑ b : Fin L, (x b-1)^2) =
      (L:ℝ)*(∑ b : Fin L, ‖blockMassVectorFourierCoordinate (b.val:ℤ) x‖^2) := by
    rw [sum_sq_blockMassVectorFourierCoordinate,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
  have hLe : (∑ b : Fin L, (x b-1)^2) ≤ (L:ℝ)^2 := by
    rw [hSum,pow_two]
    apply mul_le_mul_of_nonneg_left _ hL.le
    calc
      _ ≤ ∑ _ : Fin L, (1:ℝ) := Finset.sum_le_sum fun b _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hx b) 2).trans_eq (one_pow 2)
      _ = _ := by simp
  apply (sq_le_sq₀ (abs_nonneg _) hL.le).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg (x b-1)) (Finset.mem_univ j)).trans hLe

theorem integral_physicalRingMassIncrementSq_eq_covarianceDrop
    {W L : ℕ} [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) (a : Fin L) :
    let ν := (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))
    let K := ringWindowCovarianceFourierPath W L left U
    (∫ x, (x a-x 0)^2 ∂ν) = 2*((K 0).re-(K (blockCoordinate a : UnitAddCircle)).re) := by
  intro ν K
  have hI (i j : Fin L) : Integrable (fun x : Fin L → ℝ ↦ (x i-1)*(x j-1)) ν := by
    apply Integrable.of_bound (((continuous_apply i).sub continuous_const).mul
      ((continuous_apply j).sub continuous_const)).aestronglyMeasurable ((L:ℝ)^2)
    filter_upwards [ae_ringWindowPhysicalBlockMassProbability_abs_sub_one_le_length W L left U] with x hx
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (hx i) (hx j) (abs_nonneg _) (Nat.cast_nonneg _)
  have hM : ν.map (cyclicBlockMassShift a) = ν :=
    congrArg ProbabilityMeasure.toMeasure (ringWindowPhysicalBlockMassProbability_map_shift a left hU)
  let A (x : Fin L → ℝ) := (x 0-1)*(x 0-1)
  have hA : Continuous A := ((continuous_apply 0).sub continuous_const).mul
    ((continuous_apply 0).sub continuous_const)
  have he : (∫ x : Fin L → ℝ, (x a-1)*(x a-1) ∂ν) = ∫ x, A x ∂ν := by
    calc
      _ = ∫ x, A (cyclicBlockMassShift a x) ∂ν := by
        simp only [A,cyclicBlockMassShift,zero_add]
      _ = ∫ x, A x ∂ν.map (cyclicBlockMassShift a) :=
        (integral_map (measurable_cyclicBlockMassShift a).aemeasurable hA.aestronglyMeasurable).symm
      _ = _ := by rw [hM]
  have h0 : (blockCoordinate (0:Fin L) : UnitAddCircle) = 0 := by
    rw [show blockCoordinate (0:Fin L) = 0 by simp [blockCoordinate],AddCircle.coe_zero]
  have hCov (b : Fin L) : (K (blockCoordinate b : UnitAddCircle)).re =
      ∫ x : Fin L → ℝ, (x b-1)*(x 0-1) ∂ν := by
    unfold K
    rw [ringWindowCovarianceFourierPath_apply_grid left hU,integral_complex_ofReal,Complex.ofReal_re]
  calc
    _ = ∫ x, (x a-1)*(x a-1)+(x 0-1)*(x 0-1)-2*((x a-1)*(x 0-1)) ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by ring
    _ = _ := by
      have hs := integral_sub ((hI a a).add (hI 0 0)) ((hI a 0).const_mul 2)
      change (∫ x : Fin L → ℝ, (x a-1)*(x a-1)+(x 0-1)*(x 0-1)-2*((x a-1)*(x 0-1)) ∂ν) =
        (∫ x : Fin L → ℝ, (x a-1)*(x a-1)+(x 0-1)*(x 0-1) ∂ν) -
          ∫ x : Fin L → ℝ, 2*((x a-1)*(x 0-1)) ∂ν at hs
      rw [hs,integral_add (hI a a) (hI 0 0),integral_const_mul,he]
      dsimp only [A]
      rw [← hCov 0,h0,← hCov a]
      ring

theorem sum_ringWindowExpectedSignedMassPower_one_sub_cos_eq_incrementSq
    {W L : ℕ} [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) (a : Fin L) :
    (∑ j ∈ ringSignedFrequencies L,
      (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*ringWindowExpectedSignedMassPower W L left U j) =
      (1/2:ℝ)*∫ x, (x a-x 0)^2
        ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ)) := by
  let w := ringWindowExpectedSignedMassPower W L left U
  have h := hasSum_fourier_covarianceDrop_cos (hasSum_ringWindowCovarianceFourierPath W L left U)
    (blockCoordinate a)
  have hZero (j : ℤ) (hj : j ∉ ringSignedFrequencies L) : w j = 0 := by
    simp only [w,ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj,integral_zero]
  have hSum : (∑' j : ℤ, (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j) =
      ∑ j ∈ ringSignedFrequencies L, (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j :=
    tsum_eq_sum (fun j hj ↦ by rw [hZero j hj,mul_zero])
  calc
    _ = _ := hSum.symm.trans h.tsum_eq
    _ = _ := by
      rw [integral_physicalRingMassIncrementSq_eq_covarianceDrop left hU]
      ring

end NHBandPoisson
