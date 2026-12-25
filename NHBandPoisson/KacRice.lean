module

public import NHBandPoisson.PointwiseRegression
public import NHBandPoisson.UnlabelledIntensity

/-! The eigenpair Kac–Rice formula with an explicit Gaussian conditional law. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The expected squared Jacobian at the exact eigenpair constraint in the
pinned chart. -/
noncomputable def expectedPinnedSquaredJacobian (i : Site W ℓ) (x : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal (‖(pinnedResidualJacobianMatrix
    (conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) b) i x).det‖ ^ 2)
    ∂rowsLaw W ℓ

theorem completeDiagonal_eq_pinnedDiagonal (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) :
    completeDiagonal O (pinnedVector i x) (x i • pinnedVector i x) = pinnedDiagonal O i x := by
  funext j
  simp only [completeDiagonal, pinnedDiagonal, Pi.smul_apply, smul_eq_mul, sub_div,
    mul_div_cancel_right₀ _ (hx j)]

theorem pinnedIntensityWeight_eq_gaussianRegression (hW : 0 < W) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) :
    (∫⁻ b, pinnedIntensityWeight (assembleOffDiagonal b) i x ∂offDiagonalLaw W ℓ) =
      rowActionDensity (pinnedVector i x) (x i • pinnedVector i x) *
        expectedPinnedSquaredJacobian i x := by
  let v := pinnedVector i x
  let s : BandVector W ℓ := x i • v
  let G (A : BandMatrix W ℓ) := ‖(pinnedResidualJacobianMatrix A i x).det‖ ^ 2
  let H (A : BandMatrix W ℓ) := ENNReal.ofReal (G A)
  have hG : Continuous G := (((continuous_pinnedResidualJacobianMatrix i).comp
    (continuous_id.prodMk continuous_const)).matrix_det.norm).pow 2
  have hpos : 0 ≤ (∏ j, ‖v j‖ ^ 2)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  calc
    _ = actionDensityFromDiagonal v H s := by
      unfold actionDensityFromDiagonal
      apply lintegral_congr
      intro b
      let O := assembleOffDiagonal b
      have hd : completeDiagonal O v s = pinnedDiagonal O i x :=
        completeDiagonal_eq_pinnedDiagonal O i hx
      have hm : matrixWithAction O v s = pinnedMatrix O i x := by
        unfold matrixWithAction pinnedMatrix
        rw [hd]
      change pinnedIntensityWeight O i x =
        ENNReal.ofReal ((∏ j, ‖v j‖ ^ 2)⁻¹) * (diagonalDensity W ℓ (completeDiagonal O v s) *
          H (matrixWithAction O v s))
      rw [hd, hm]
      unfold pinnedIntensityWeight H G
      rw [div_eq_inv_mul, ENNReal.ofReal_mul hpos]
      ac_rfl
    _ = actionDensityFromRegression v H s :=
      congrFun (actionDensity_eq_of_nonnegContinuous hW v hx hG (fun _ ↦ sq_nonneg _)) s
    _ = _ := by
      unfold actionDensityFromRegression expectedPinnedSquaredJacobian H G
      rfl

/-- Exact Kac–Rice integral for the counting intensity in the pinned chart.
The Gaussian regression in the integrand is evaluated at the constraint
itself, including prescribed actions of zero probability. -/
theorem lintegral_countingMeasure_pinnedCoordinates_kacRice (hW : 0 < W) (hℓ : 4 ≤ ℓ)
    (i : Site W ℓ) {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (pinnedCoordinates i p) ∂rightEigenpairCountingMeasure W ℓ) =
      ∫⁻ x in pinnedDomain i,
        rowActionDensity (pinnedVector i x) (x i • pinnedVector i x) *
          expectedPinnedSquaredJacobian i x * F x ∂(volume : Measure (BandVector W ℓ)) := by
  rw [lintegral_countingMeasure_pinnedCoordinates_density hW hℓ i hF]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
  rw [pinnedIntensityWeight_eq_gaussianRegression hW i hx]

theorem blockMass_pos_of_coords_ne_zero (hW : 0 < W) (v : BandVector W ℓ)
    (hv : ∀ i, v i ≠ 0) (b : Fin ℓ) : 0 < blockMass v b := by
  let a : Fin W := ⟨0, hW⟩
  exact (sq_pos_of_pos (norm_pos_iff.mpr (hv (b, a)))).trans_le
    (Finset.single_le_sum (f := fun r : Fin W ↦ ‖v (b, r)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))

/-- Eq. (2.2) in pinned coordinates, with the ring energy and block-mass
powers from the density computation inserted. -/
theorem lintegral_countingMeasure_pinnedCoordinates_kacRice_energy (hW : 0 < W) (hℓ : 4 ≤ ℓ)
    (i : Site W ℓ) {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (pinnedCoordinates i p) ∂rightEigenpairCountingMeasure W ℓ) =
      ∫⁻ x in pinnedDomain i,
        ENNReal.ofReal (((W : ℝ) / Real.pi * Real.exp (-‖x i‖ ^ 2)) ^ (W * ℓ) *
          Real.exp (-(W : ℝ) * periodicEnergy (‖x i‖ ^ 2)
            (logMassIncrements (fun k ↦ Real.log (blockMass (pinnedVector i x) k)))) /
          ∏ k, blockMass (pinnedVector i x) k ^ W) *
          expectedPinnedSquaredJacobian i x * F x ∂(volume : Measure (BandVector W ℓ)) := by
  rw [lintegral_countingMeasure_pinnedCoordinates_kacRice hW hℓ i hF]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
  rw [rowActionDensity_at_smul_eq_periodicEnergy (by omega : 3 ≤ ℓ) hW _
    (blockMass_pos_of_coords_ne_zero hW _ hx)]

end NHBandPoisson
