module

public import NHBandPoisson.PoissonColumnTransferCost
public import NHBandPoisson.PoissonColumnSharp

/-! For short paths an exponential loss in W is harmless at a
moment of order W. The resulting first moment bound applies to each
block and to the entire three-block window. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- At exponent W/8, an exp(C W) bound costs only a constant after
taking the first moment, independently of the width. -/
theorem poisson_short_mean_of_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W C : ℝ} (hw : 8 ≤ W)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : (∫⁻ x, ENNReal.ofReal ((f x) ^ (W/8)) ∂μ) ≤ ENNReal.ofReal (Real.exp (C*W))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (2*Real.exp (8*C)) := by
  let A := Real.exp (8*C)
  have ha : 0 < A := Real.exp_pos _
  let p := W/8
  have hp : 1 ≤ p := by unfold p; linarith
  have he : A^p = Real.exp (C*W) := by
    rw [Real.rpow_def_of_pos ha]
    unfold A p
    rw [Real.log_exp]
    congr 1
    ring
  have ht (x : Ω) : f x ≤ A + (A / A^p) * (f x)^p := by
    by_cases hx : f x ≤ A
    · have := hf x
      exact hx.trans (le_add_of_nonneg_right (by positivity))
    have hx' : 1 ≤ f x / A := (one_le_div ha).mpr (le_of_not_ge hx)
    have hle := Real.rpow_le_rpow_of_exponent_le hx' hp
    rw [Real.rpow_one,Real.div_rpow (hf x) ha.le] at hle
    apply le_add_of_nonneg_of_le ha.le
    exact ((div_le_iff₀ ha).mp hle).trans_eq (by ring)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal A + ENNReal.ofReal (A/A^p) *
        ENNReal.ofReal ((f x)^p) ∂μ := by
      apply lintegral_mono
      intro x
      have := hf x
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add ha.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal (ht x)
    _ = ENNReal.ofReal A + ENNReal.ofReal (A/A^p) *
        ∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal (A/A^p) * ENNReal.ofReal (Real.exp (C*W)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h zero_le)
    _ = _ := by
      rw [← he,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ (by positivity),
        ← ENNReal.ofReal_add ha.le ha.le,two_mul]

/-- The numerator is bounded by the sum over the target blocks and
the denominator is bounded below by the source block. -/
theorem poisson_short_window_of_blocks (hw : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ a : Fin n, (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i a (revisedCoreCompletion w X))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal A) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (revisedCoreCompletion w X))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (3*A) := by
  let F (a : Fin n) (X : BandMatrix W n) :=
    ENNReal.ofReal (revisedCoreBlockQuot i a (revisedCoreCompletion w X))
  have hm (a) : Measurable (F a) :=
    ((measurable_revisedCoreBlockQuot i a).comp (measurable_revisedCoreCompletion W n w)).ennreal_ofReal
  have hcard : ((revisedCoreBlocks k).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le k
  calc
    _ ≤ ∫⁻ X, ∑ a ∈ revisedCoreBlocks k, F a X ∂openMatrixLaw W n := by
      apply lintegral_mono_ae
      filter_upwards [ae_revisedCoreCompletion_det hw w,
        ae_revisedCore_diagonal_det hw (revisedCoreShift W n w)
          (Function.Embedding.subtype (fun j ↦ j ≠ i))] with X hd hm'
      let T := revisedCoreCompletion w X
      have hi : T⁻¹ i i ≠ 0 := by
        rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
          adjugate_diag_eq_det_delete]
        exact mul_ne_zero (inv_ne_zero hd) hm'
      have hp := revisedCore_block_source_pos T i hi
      unfold F
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ revisedCoreBlockQuot_nonneg i a _)]
      apply ENNReal.ofReal_le_ofReal
      simp only [revisedCoreBlockQuot,← Finset.sum_div]
      exact div_le_div₀ (Finset.sum_nonneg fun a _ ↦ Real.sqrt_nonneg _)
        (poisson_column_window_bounds i k (T⁻¹.col i)).2 hp
        (poisson_column_window_bounds i i.1 (T⁻¹.col i)).1
    _ = ∑ a ∈ revisedCoreBlocks k, ∫⁻ X, F a X ∂openMatrixLaw W n :=
      lintegral_finsetSum _ (fun a _ ↦ hm a)
    _ ≤ ∑ _a ∈ revisedCoreBlocks k, ENNReal.ofReal A := Finset.sum_le_sum fun a _ ↦ h a
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hA),Finset.sum_const,nsmul_eq_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hA)

end NHBandPoisson
