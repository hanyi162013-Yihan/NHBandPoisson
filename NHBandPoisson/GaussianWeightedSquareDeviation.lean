module

public import NHBandPoisson.GaussianProductSquareSumBound

/-! Uniformly bounded weights preserve the variance scale of
a sum of independent Gaussian squares. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace NHBandPoisson

theorem measure_weightedSquareSum_gaussianPi_deviation_le (N : ℕ) (v : ℝ≥0)
    (w : Fin N → ℝ) {M ε : ℝ} (hw : ∀ i, |w i| ≤ M) (hε : 0 < ε) :
    let μ := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 v)
    μ {x | ε ≤ |(∑ i, w i*(x i)^2) - (∑ i, w i)*(v:ℝ)|} ≤
      ENNReal.ofReal ((N:ℝ)*M^2*gaussianStandardFourthMoment*(v:ℝ)^2/ε^2) := by
  intro μ
  let X (x : Fin N → ℝ) := ∑ i, w i*(x i)^2
  let Y (i : Fin N) (x : ℝ) := w i*x^2
  have hEval (i : Fin N) : MeasurePreserving (fun x : Fin N → ℝ ↦ x i) μ (gaussianReal 0 v) :=
    measurePreserving_eval _ i
  have hY (i : Fin N) : MemLp (Y i) 2 (gaussianReal 0 v) :=
    (memLp_sq_gaussianReal_zero v).const_mul (w i)
  have hLp (i : Fin N) : MemLp (fun x : Fin N → ℝ ↦ Y i (x i)) 2 μ :=
    (hY i).comp_measurePreserving (hEval i)
  have hX : MemLp X 2 μ := by
    simpa only [X,Y,Finset.sum_apply] using memLp_finsetSum (s := Finset.univ) (fun i _ ↦ hLp i)
  have hMean : (∫ x, X x ∂μ) = (∑ i, w i)*(v:ℝ) := by
    change (∫ x, ∑ i, Y i (x i) ∂μ) = _
    rw [integral_finsetSum _ (fun i _ ↦ (hLp i).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hM : Measurable (Y i) := (measurable_id.pow_const 2).const_mul _
    have h := integral_map (μ := μ) (hEval i).measurable.aemeasurable hM.aestronglyMeasurable
    rw [(hEval i).map_eq] at h
    rw [← h]
    unfold Y
    rw [integral_const_mul,integral_sq_gaussianReal_zero]
  have hVar : variance X μ ≤ (N:ℝ)*M^2*gaussianStandardFourthMoment*(v:ℝ)^2 := by
    have he : X = ∑ i : Fin N, fun x : Fin N → ℝ ↦ Y i (x i) := by
      funext x
      simp only [X,Y,Finset.sum_apply]
    rw [he,variance_sum_pi (μ := fun _ : Fin N ↦ gaussianReal 0 v) (X := Y) hY]
    calc
      _ ≤ ∑ _ : Fin N, M^2*gaussianStandardFourthMoment*(v:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        unfold Y
        rw [variance_const_mul]
        have hW := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
        rw [sq_abs] at hW
        exact (mul_le_mul hW (variance_sq_gaussianReal_zero_le v) (variance_nonneg _ _) (sq_nonneg M)).trans_eq
          (by ring)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have h := meas_ge_le_variance_div_sq hX hε
  rw [hMean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hVar (sq_nonneg _)))

end NHBandPoisson
