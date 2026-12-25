module

public import NHBandPoisson.RevisedCorePath
public import NHBandPoisson.OpenResolventColumnSymmetry

/-! Section 4.1, columns of the inverse. Integrate over the deleted
Gaussian row before averaging over its exterior. The variance involves
all blocks in the support of the row, including at physical endpoints. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The block ratio with the whole source neighborhood in the denominator. -/
def poissonColumnSourceRatio (i : Site W n) (k : Fin n) (v : BandVector W n) :=
  Real.sqrt (blockMass v k / ∑ b ∈ revisedCoreBlocks i.1, blockMass v b)

theorem poisson_column_source_mass (i : Site W n) (v : BandVector W n) :
    (∑ j : AdjacentRowColumns OpenAdjacent i, ‖v j.val‖^2) =
      ∑ b ∈ revisedCoreBlocks i.1, blockMass v b := by
  rw [← restrictedMass_revisedCoreSites_open,restrictedMass,revisedCoreSites,Finset.sum_map]
  rfl

theorem poisson_column_source_ratio_le (i : Site W n) (k : Fin n) (v : BandVector W n)
    (hv : 0 < blockMass v i.1) : poissonColumnSourceRatio i k v ≤ probeMassRatio i k v := by
  unfold poissonColumnSourceRatio probeMassRatio
  rw [← poisson_column_source_mass]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv (blockMass_le_activeOpenRow v i))

private theorem source_normalize (hW : 0 < W) (i : Site W n) (k : Fin n) (v : BandVector W n) :
    let s : ℝ := 2 * (((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
    let U := ∑ j : AdjacentRowColumns OpenAdjacent i, ‖v j.val‖ ^ 2
    (1 + (1 - (1/2:ℝ))⁻¹) * (blockMass v k / (s*U)) ^ (1/2:ℝ) =
      3 * Real.sqrt (3 * W) * poissonColumnSourceRatio i k v := by
  intro s U
  have hsInv : s⁻¹ = 3 * (W:ℝ) := by
    unfold s
    push_cast
    field_simp
    ring
  have he : blockMass v k / (s*U) = (3 * W) * (blockMass v k / U) := by
    rw [← hsInv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,show 1 + (1 - (1/2:ℝ))⁻¹ = 3 by norm_num,← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : 0 ≤ 3*(W:ℝ)),mul_assoc,poissonColumnSourceRatio,
    ← poisson_column_source_mass]

/-- Conditional on any exterior with nonsingular principal minor, the
bound retains the entire source variance and the exact target block. -/
theorem poisson_column_source_conditional (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n)
    (Q : BandMatrix W n) (hQ : (principalMinor (shiftedBandMatrix Q w) i).det ≠ 0) :
    let e := Function.Embedding.subtype (fun j : Site W n ↦ OpenAdjacent i.1 j.1)
    (∫⁻ x, ENNReal.ofReal (Real.sqrt
        (blockMass ((shiftedBandMatrix (addGaussianRow Q i e x) w)⁻¹.col i) k))
      ∂Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent i ↦ entryLaw W)) ≤
    ENNReal.ofReal (3 * Real.sqrt (3 * W)) * ENNReal.ofReal
      (poissonColumnSourceRatio i k (pinnedRowCandidate Q w i)) := by
  intro e
  have hi : i ∈ Set.range e := ⟨⟨i,Or.inl rfl⟩,rfl⟩
  have h := lintegral_conditional_resolventColumn_le Q w i e hi hQ (boxBlockSites W k)
    (by positivity : (0:ℝ≥0) < (6 * (W:ℝ≥0))⁻¹)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp_rw [restrictedMass_boxBlockSites] at h
  simp_rw [Real.sqrt_eq_rpow,entryLaw_eq_circularGaussian]
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← Real.sqrt_eq_rpow (3 * W)]
  exact congrArg ENNReal.ofReal (source_normalize hW i k (pinnedRowCandidate Q w i))

set_option maxHeartbeats 700000 in
/-- The conditional inequality holds for almost every exterior sampled
from the ordinary open path law. -/
theorem ae_poisson_column_source_conditional (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n) :
    let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
    ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      (∫⁻ y, ENNReal.ofReal (Real.sqrt
          (blockMass ((shiftedBandMatrix (assembleSplitBoxRow P i (x,y)) w)⁻¹.col i) k))
        ∂Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)) ≤
      ENNReal.ofReal (3 * Real.sqrt (3 * W)) * ENNReal.ofReal
        (poissonColumnSourceRatio i k (pinnedRowCandidate (assembleBoxRowExterior P i x) w i)) := by
  intro P
  have hExt : ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) w) i).det ≠ 0 := by
    apply ae_boxRowExterior_minor_ne_zero
    unfold P
    rw [← openMatrixLaw_eq_map_splitBoxRow]
    exact ae_openShiftedPrincipalMinor_ne_zero hW w i
  filter_upwards [hExt] with x hx
  exact poisson_column_source_conditional hW w i k (assembleBoxRowExterior P i x) hx

/-- Average the conditional estimate over the exterior. The pinned
candidate is independent of the values in the refreshed row. -/
theorem poisson_column_source_integral (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n) :
    (∫⁻ X, ENNReal.ofReal (Real.sqrt (blockMass ((shiftedBandMatrix X w)⁻¹.col i) k))
      ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (3 * Real.sqrt (3 * W)) *
      ∫⁻ X, ENNReal.ofReal (poissonColumnSourceRatio i k (pinnedRowCandidate X w i))
        ∂openMatrixLaw W n := by
  let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let F (X : BandMatrix W n) :=
    ENNReal.ofReal (Real.sqrt (blockMass ((shiftedBandMatrix X w)⁻¹.col i) k))
  let G (v : BandVector W n) := ENNReal.ofReal (poissonColumnSourceRatio i k v)
  have hF : Measurable F := by
    simp only [F,Real.sqrt_eq_rpow]
    exact measurable_resolventBlockColumnMoment w k i (1/2)
  have hG : Measurable G :=
    ((continuous_blockMass k).measurable.div (Finset.measurable_fun_sum _
      (fun b _ ↦ (continuous_blockMass b).measurable))).sqrt.ennreal_ofReal
  have hz := (continuous_assembleSplitBoxRow P i).measurable
  have hZ : Measurable (fun p ↦ F (assembleSplitBoxRow P i p)) := hF.comp hz
  change (∫⁻ X, F X ∂openMatrixLaw W n) ≤ ENNReal.ofReal (3 * Real.sqrt (3 * W)) *
    ∫⁻ X, G (pinnedRowCandidate X w i) ∂openMatrixLaw W n
  rw [lintegral_openPinnedRowCandidate_eq_exterior w i G hG,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,openMatrixLaw_eq_map_splitBoxRow W n i,
    lintegral_map hF hz,lintegral_prod _ hZ.aemeasurable]
  exact lintegral_mono_ae (ae_poisson_column_source_conditional hW w i k)

/-- Retaining just the source block gives the deleted-row ratio at
exponent one half in (4.4). No length or bulk condition is used here. -/
theorem poisson_column_source_le_ratio (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n) :
    (∫⁻ X, ENNReal.ofReal (Real.sqrt (blockMass ((shiftedBandMatrix X w)⁻¹.col i) k))
      ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (3 * Real.sqrt (3 * W)) *
      ∫⁻ X, ENNReal.ofReal (probeMassRatio i k (pinnedRowCandidate X w i))
        ∂openMatrixLaw W n :=
  (poisson_column_source_integral hW w i k).trans (mul_le_mul_of_nonneg_left
    (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal
      (poisson_column_source_ratio_le i k _ (blockMass_pinnedRowCandidate_pos X w i))) zero_le)

end NHBandPoisson
