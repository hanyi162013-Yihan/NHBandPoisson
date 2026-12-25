module

public import NHBandPoisson.SchurFlagDeterminantBounds
public import NHBandPoisson.SchurFlagNoiseMoments

/-! The complementary determinant moment grows at most polynomially in the Schur cost. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

def schurFlagComplementGaussianMoment
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (σ : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (schurFlagComplementMomentConstant k m) *
    ∫⁻ x : SchurFlagSplitRows S q, ENNReal.ofReal ((1+∑ r, directionLengthSq (x r))^(k*m))
      ∂schurFlagRegressionSampleLaw S q σ

theorem schurFlagComplementGaussianMoment_ne_top
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (σ : ℝ≥0) :
    schurFlagComplementGaussianMoment S q σ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_schurFlagRegressionSampleLaw_energy_pow_ne_top S q σ _)

theorem lintegral_schurFlagRegressionComplementDetWeight_le_poly
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (σ : ℝ≥0) (u : ComplexUnitary R) (A : Matrix (Fin k) (Fin k) ℂ)
    (z : Fin k → ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0)
    {β : ℝ} (hβ₀ : 0≤β) (hβ : schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A≤β)
    (hz : ∀ j,‖z j‖^2≤β) :
    let S := schurFlagReindexedRingSupport d
    (∫⁻ x, schurFlagUnitaryComplementDetWeight u z (schurFlagSplitRowsMatrix S q
      (schurFlagIntrinsicRegressionMap S q (schurFlagUnitaryColumns u,A) x))
      ∂schurFlagRegressionSampleLaw S q σ) ≤
      schurFlagComplementGaussianMoment S q σ * ENNReal.ofReal ((1+β)^(k*m)) := by
  intro S
  let μ := schurFlagRegressionSampleLaw S q σ
  let E (x : SchurFlagSplitRows S q) := ∑ r, directionLengthSq (x r)
  let C := schurFlagComplementMomentConstant k m
  have hC : 0 ≤ C := by unfold C schurFlagComplementMomentConstant; positivity
  have he (x : SchurFlagSplitRows S q) : 0 ≤ E x :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let c₀ := ENNReal.ofReal C * ENNReal.ofReal ((1+β)^(k*m))
  have hab (x : SchurFlagSplitRows S q) :
      ENNReal.ofReal (C * (1+β+E x)^(k*m)) ≤
        c₀ * ENNReal.ofReal ((1+E x)^(k*m)) := by
    have hh : 1+β+E x ≤ (1+β)*(1+E x) := by nlinarith only [mul_nonneg hβ₀ (he x)]
    have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [hβ₀,he x]) hh (k*m)) hC)
    rw [mul_pow] at h
    simpa only [c₀,ENNReal.ofReal_mul hC,
      ENNReal.ofReal_mul (show 0 ≤ (1+β)^(k*m) by positivity),mul_assoc] using h
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (C * (1+β+E x)^(k*m)) ∂μ :=
      lintegral_mono (schurFlagUnitaryComplementDetWeight_regressionAt_le d q hW u A z hV hβ hz)
    _ ≤ ∫⁻ x, c₀ * ENNReal.ofReal ((1+E x)^(k*m)) ∂μ := lintegral_mono hab
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      let I := ∫⁻ x, ENNReal.ofReal ((1+E x)^(k*m)) ∂μ
      change (ENNReal.ofReal C * ENNReal.ofReal ((1+β)^(k*m))) * I =
        (ENNReal.ofReal C * I) * ENNReal.ofReal ((1+β)^(k*m))
      ac_rfl

theorem schurFlagHaarDetMoment_le_poly_cost
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (σ : ℝ≥0) (u : ComplexUnitary R) (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let S := schurFlagReindexedRingSupport d
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)
    schurFlagHaarDetMoment S q σ u z v ≤
      schurFlagComplementGaussianMoment S q σ * ENNReal.ofReal ((1+α)^(k*m)) := by
  intro S α
  let A := schurFlagUpperOfSpectral z v
  have hCost := trace_conjTranspose_mul_le_schurFlagRingSchurCost d q hW
    (schurFlagUnitaryColumns u) A (schurFlagUnitaryColumns_gram u) hV
  have hα : 0≤α := by
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq] at hCost
    exact (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hCost
  have hz (j : Fin k) : ‖z j‖^2≤α := by
    rw [← schurFlagUpperOfSpectral_diag z v j]
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq] at hCost
    have hE : ‖A j j‖^2≤directionLengthSq (A j) :=
      Finset.single_le_sum (f:=fun s ↦ ‖A j s‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact hE.trans ((Finset.single_le_sum (f:=fun i ↦ directionLengthSq (A i))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hCost)
  exact lintegral_schurFlagRegressionComplementDetWeight_le_poly d q hW σ u A z hV hα le_rfl hz

end NHBandPoisson
