module

public import NHBandPoisson.GaussianRowArrayScaling
public import NHBandPoisson.GaussianRowGramConcentration

/-! A Haar row frame multiplied by the square root of the width is
an iid Gaussian array multiplied by the inverse square root of its
normalized row Gram matrix. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator NNReal ComplexOrder

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def inverseSqrtComplexRowGramAverage {W : ℕ} (z : Matrix I (Fin W) ℂ) : Matrix I I ℂ :=
  (CFC.sqrt (averagedComplexRowGram z))⁻¹

theorem complexRowGram_inv_sqrt_width_smul {W : ℕ} (z : Matrix I (Fin W) ℂ) :
    complexRowGram (((Real.sqrt (W : ℝ))⁻¹ : ℂ) • z) = averagedComplexRowGram z := by
  unfold complexRowGram averagedComplexRowGram
  rw [Matrix.conjTranspose_smul]
  have hStar : star ((↑(Real.sqrt (W : ℝ)) : ℂ)⁻¹) = (↑(Real.sqrt (W : ℝ)) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  rw [hStar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hScale : ((↑(Real.sqrt (W : ℝ)) : ℂ)⁻¹) * (↑(Real.sqrt (W : ℝ)) : ℂ)⁻¹ = (((W : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv]
  rw [hScale]
  rfl

theorem sqrt_width_smul_polarNormalized_scaledRows {W : ℕ} (hW : 0 < W) (z : Matrix I (Fin W) ℂ) :
    (Real.sqrt (W : ℝ) : ℂ) • polarNormalizedComplexRows (((Real.sqrt (W : ℝ))⁻¹ : ℂ) • z) =
      inverseSqrtComplexRowGramAverage z * z := by
  unfold polarNormalizedComplexRows inverseSqrtComplexRowGramAverage
  rw [complexRowGram_inv_sqrt_width_smul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hW)).ne'), one_smul]

set_option maxHeartbeats 3200000 in
theorem map_scaled_haarRowFrame_eq_gaussianFactor {W : ℕ} (hW : 0 < W) (e : I ↪ Fin W) :
    (complexUnitaryHaar (Fin W)).map (fun U ↦ (Real.sqrt (W : ℝ) : ℂ) • unitaryRowFrame e U) =
      (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).map
        (fun z ↦ inverseSqrtComplexRowGramAverage z * z) := by
  let c := (Real.sqrt (W : ℝ))⁻¹
  let S (z : Matrix I (Fin W) ℂ) := (c : ℂ) • z
  let T (z : Matrix I (Fin W) ℂ) := (Real.sqrt (W : ℝ) : ℂ) • z
  let σ : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩ * (1 / 2)
  have hσ : σ ≠ 0 := by
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hW))
    have hSq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) ≠ 0 := by
      intro h
      exact (pow_ne_zero 2 hc.ne') (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h)
    exact mul_ne_zero hSq (by norm_num)
  have hS : MeasurePreserving S (circularGaussianRowArrayLaw I (Fin W) (1 / 2))
      (circularGaussianRowArrayLaw I (Fin W) σ) := measurePreserving_smul_circularGaussianRowArray _ c
  have hT : Measurable T := ((continuous_const (y := (Real.sqrt (W : ℝ) : ℂ))).smul
    (continuous_id (X := Matrix I (Fin W) ℂ))).measurable
  have hP : Measurable (polarNormalizedComplexRows (I := I) (J := Fin W)) := measurable_polarNormalizedComplexRows
  have hFrame := map_gaussianRows_polarNormalized_eq_haarRowFrame hσ e
  change (complexUnitaryHaar (Fin W)).map (T ∘ unitaryRowFrame e) = _
  rw [← Measure.map_map hT (continuous_unitaryRowFrame e).measurable, ← hFrame, ← hS.map_eq,
    Measure.map_map hP hS.measurable, Measure.map_map hT (hP.comp hS.measurable)]
  congr 1
  funext z
  simpa only [T, S, c, Function.comp_apply, Complex.ofReal_inv] using
    sqrt_width_smul_polarNormalized_scaledRows hW z

end NHBandPoisson
