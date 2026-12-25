module

public import NHBandPoisson.CrossoverFrozenShearTransferMoments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A width-independent tube contains all but an arbitrarily small
part of the frozen law throughout a bounded critical window. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem exists_uniform_crossoverFrozenShearTransferHeight_tube
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ {n : ℕ} {q W : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1 - δ) (hW : 0 < W),
      (n + 1 : ℝ) / W ≤ M →
      let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
      let μ := ginibreFrameHierarchicalLaw n q W hK k
      let ν := ginibreScalarTangentFreeLaw n q W
      (μ.prod ν) {p | T < crossoverFrozenShearTransferHeight p} ≤ ENNReal.ofReal ε := by
  obtain ⟨A, B, hA, hB, hE⟩ := exists_lintegral_exp_crossoverFrozenShearTransferHeight_le hδ hδ' k
  let C := A * Real.sqrt M + B * M
  let T := C - Real.log ε
  refine ⟨T, ?_⟩
  intro n q W hq hBulk hW hWidth hK μ ν
  let v : ℝ := (n + 1 : ℝ) / W
  let P := (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)
  let f (p : P) := ENNReal.ofReal (Real.exp (crossoverFrozenShearTransferHeight p))
  let r := ENNReal.ofReal (Real.exp T)
  have hf : Measurable f := (Real.measurable_exp.comp measurable_crossoverFrozenShearTransferHeight).ennreal_ofReal
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hInt : (∫⁻ p, f p ∂μ.prod ν) ≤ ENNReal.ofReal (Real.exp C) := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (A * Real.sqrt v + B * v)) := by
        simpa only [mul_one, one_pow, one_mul] using hE hq hBulk hW (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWidth) hA.le)
          (mul_le_mul_of_nonneg_left hWidth hB.le)
  have hSub : {p : P | T < crossoverFrozenShearTransferHeight p} ⊆ {p : P | r ≤ f p} :=
    fun _ hp ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hp.le)
  calc
    _ ≤ (∫⁻ p, f p ∂μ.prod ν) / r :=
      (measure_mono hSub).trans (meas_ge_le_lintegral_div hf.aemeasurable hr ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (Real.exp C) / r := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' hInt le_rfl
    _ = ENNReal.ofReal ε := by
      unfold r
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_neg, ← Real.exp_add]
      simp [T, Real.exp_log hε]

end NHBandPoisson
