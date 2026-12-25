module

public import NHBandPoisson.RevisedCoreRotationTail
public import NHBandPoisson.RevisedCoreMarkov

/-! The reciprocal squared norm of each inverse row has mean at most
1/(3W), so the row has squared norm at least W with probability at least
two thirds. This gives a numerical lower bound on the entry tails. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W : ℕ}
local notation "R" => Site W 2
local notation "M" => BandMatrix W 2

theorem revisedCore_row_small (hW : 0 < W) (j : R) (X : M) (hd : X.det ≠ 0)
    (h : ∑ i, ‖X⁻¹ j i‖^2 < W) : 1/(W:ℝ) ≤ revisedCoreHeight j X := by
  let D := ∑ i, ‖X.adjugate j i‖^2
  have hp : 0 < D := by
    by_contra! hn
    have hz : ∀ i, X.adjugate j i = 0 := by
      intro i
      have hi : ‖X.adjugate j i‖^2 ≤ D :=
        Finset.single_le_sum (f:=fun k ↦ ‖X.adjugate j k‖^2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact norm_eq_zero.mp (by nlinarith)
    exact hd (by rw [Matrix.det_eq_sum_mul_adjugate_col _ j]; simp [hz])
  rw [revisedCore_inverse_row_sq,div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hd))] at h
  rw [revisedCoreHeight,div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm _ (W:ℝ)]
  exact h.le

theorem revisedCore_entry_tail (hW : 0 < W) (μ : Measure M) [IsProbabilityMeasure μ]
    (h : RevisedCoreColumnMoment W μ) (hd : ∀ᵐ X ∂μ, X.det ≠ 0)
    (hU : RevisedCoreEndRotations (revisedCoreInverseLaw μ)) (j : R) :
    (W:ℝ)/18 ≤ ∑ i, (revisedCoreInverseLaw μ).real {Y | 1/4 ≤ ‖Y j i‖^2} := by
  let ν := revisedCoreInverseLaw μ
  let S := {Y : M | W ≤ ∑ i, ‖Y j i‖^2}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun k _ ↦
      (measurable_id.eval_matrix (i:=j) (j:=k)).norm.pow_const 2))
  have hp : ν Sᶜ ≤ ENNReal.ofReal (1/3) := by
    unfold ν revisedCoreInverseLaw
    rw [Measure.map_apply measurable_complexMatrixInverse hS.compl]
    have hb := revisedCore_markov μ _ (measurable_revisedCoreHeight j).ennreal_ofReal.aemeasurable
      (by positivity : 0 < 1/(W:ℝ)) (revisedCore_height_mean μ h j)
    rw [show 1/(3*(W:ℝ))/(1/W) = 1/3 by field_simp] at hb
    refine le_trans (measure_mono_ae ?_) hb
    filter_upwards [hd] with X hX
    intro hx
    exact ENNReal.ofReal_le_ofReal (revisedCore_row_small hW j X hX (lt_of_not_ge hx))
  have hr : ν.real Sᶜ ≤ 1/3 := by
    rw [Measure.real,← ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/3)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  let : IsProbabilityMeasure (revisedCoreInverseLaw μ) :=
    (Measure.isProbabilityMeasure_map_iff measurable_complexMatrixInverse.aemeasurable).mpr inferInstance
  rw [measureReal_compl hS,probReal_univ] at hr
  have hu := revisedCore_row_tail hW _ hU j
  have hl : (W:ℝ)*(2/3) ≤ W*ν.real S := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [hl.trans hu]

end NHBandPoisson
