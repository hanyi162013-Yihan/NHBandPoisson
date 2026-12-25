module

public import NHBandPoisson.EigenlineBlockDirectionLaw
public import NHBandPoisson.UnitaryHaarCoordinateCovariance

/-! The squared direction overlap within a block can be read from the
line projectors, so it does not depend on the choice of phases. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace NHBandPoisson

variable {W L : ℕ}

def blockProjectorDirectionOverlap (P Q : BandMatrix W L) (b : Fin L) : ℝ :=
  (∑ i : Fin W, ∑ j : Fin W, P (b, i) (b, j) * Q (b, j) (b, i)).re /
    (markedBlockMass P b * markedBlockMass Q b)

theorem measurable_blockProjectorDirectionOverlap (b : Fin L) :
    Measurable (fun p : BandMatrix W L × BandMatrix W L ↦ blockProjectorDirectionOverlap p.1 p.2 b) := by
  apply Measurable.div
  · apply Complex.continuous_re.measurable.comp
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact ((continuous_id.matrix_elem (b, i) (b, j)).measurable.comp measurable_fst).mul
      ((continuous_id.matrix_elem (b, j) (b, i)).measurable.comp measurable_snd)
  · exact ((continuous_markedBlockMass b).measurable.comp measurable_fst).mul
      ((continuous_markedBlockMass b).measurable.comp measurable_snd)

theorem norm_sq_normalizedDirection_inner {I : Type*} [Fintype I] (v w : I → ℂ) :
    ‖∑ i, conj (normalizedGaussianDirection v i) * normalizedGaussianDirection w i‖ ^ 2 =
      ‖∑ i, conj (v i) * w i‖ ^ 2 / (directionLengthSq v * directionLengthSq w) := by
  let a := (Real.sqrt (directionLengthSq v))⁻¹
  let b := (Real.sqrt (directionLengthSq w))⁻¹
  have hV : 0 ≤ directionLengthSq v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW : 0 ≤ directionLengthSq w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h : (∑ i, conj (normalizedGaussianDirection v i) * normalizedGaussianDirection w i) =
      ((a : ℂ) * (b : ℂ)) * ∑ i, conj (v i) * w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change conj ((a : ℂ) * v i) * ((b : ℂ) * w i) = _
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, mul_pow]
  change ((Real.sqrt (directionLengthSq v))⁻¹) ^ 2 * ((Real.sqrt (directionLengthSq w))⁻¹) ^ 2 * _ = _
  rw [inv_pow, inv_pow, Real.sq_sqrt hV, Real.sq_sqrt hW, ← mul_inv, div_eq_mul_inv, mul_comm]

theorem blockProjectorDirectionOverlap_lineProjector (v w : BandVector W L) (b : Fin L) :
    blockProjectorDirectionOverlap (lineProjector v) (lineProjector w) b =
      ‖∑ i : Fin W, conj (normalizedGaussianDirection (fun j ↦ v (b, j)) i) *
        normalizedGaussianDirection (fun j ↦ w (b, j)) i‖ ^ 2 := by
  rw [norm_sq_normalizedDirection_inner]
  unfold blockProjectorDirectionOverlap
  rw [markedBlockMass_lineProjector, markedBlockMass_lineProjector]
  congr 1
  let d := ∑ i : Fin W, conj (v (b, i)) * w (b, i)
  have hProd : (∑ i : Fin W, ∑ j : Fin W, (lineProjector v) (b, i) (b, j) *
      (lineProjector w) (b, j) (b, i)) = conj d * d := by
    calc
      _ = (∑ i : Fin W, v (b, i) * conj (w (b, i))) * (∑ j : Fin W, conj (v (b, j)) * w (b, j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [lineProjector, Matrix.vecMulVec_apply, Complex.conjCLE_apply]
        ring
      _ = _ := by simp only [d, map_sum, map_mul, Complex.conj_conj]
  rw [hProd, mul_comm (conj d) d, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem norm_sq_inner_le_one_of_directionLengthSq_eq_one {I : Type*} [Fintype I]
    {v w : I → ℂ} (hv : directionLengthSq v = 1) (hw : directionLengthSq w = 1) :
    ‖∑ i, conj (v i) * w i‖ ^ 2 ≤ 1 := by
  have hNorm : ‖∑ i, conj (v i) * w i‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ := by
    simpa only [norm_mul, Complex.norm_conj] using norm_sum_le Finset.univ (fun i ↦ conj (v i) * w i)
  calc
    _ ≤ (∑ i, ‖v i‖ * ‖w i‖) ^ 2 := by gcongr
    _ ≤ directionLengthSq v * directionLengthSq w :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖v i‖) (fun i ↦ ‖w i‖)
    _ = 1 := by rw [hv, hw, mul_one]

theorem blockProjectorDirectionOverlap_lineProjector_mem_Icc (v w : BandVector W L) (b : Fin L)
    (hv : 0 < blockMass v b) (hw : 0 < blockMass w b) :
    blockProjectorDirectionOverlap (lineProjector v) (lineProjector w) b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [blockProjectorDirectionOverlap_lineProjector]
  refine ⟨sq_nonneg _, norm_sq_inner_le_one_of_directionLengthSq_eq_one ?_ ?_⟩
  · exact directionLengthSq_normalizedGaussianDirection fun h ↦ hv.ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  · exact directionLengthSq_normalizedGaussianDirection fun h ↦ hw.ne' ((directionLengthSq_eq_zero_iff _).mpr h)

end NHBandPoisson
