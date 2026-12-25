module

public import PeriodicBands.ChronologicalErrorBudget

/-! # Lemma C.7 for a fixed finite family of centered unit-variance laws

All concentration constants and the vanishing noise budget are extracted
from the original laws. The event uses an exponential determinant cutoff,
so singular matrices are included. The estimate is uniform in every
complex deformation and every positive integer q.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem noiseEnergyFailureBudget_nonneg {F : Type*} [Fintype F]
    (laws : F → RealEntryLaw) {B : ℝ} (hB : 0 ≤ B) (w : ℕ) :
    0 ≤ noiseEnergyFailureBudget laws B w := by
  have hFamily : 0 ≤ familySecondMomentExcess laws w :=
    Finset.sum_nonneg (fun f _ => secondMomentExcess_nonneg (laws f) w)
  unfold noiseEnergyFailureBudget
  exact add_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg hB hFamily)

theorem finite_family_original_determinant_lower_tail {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ r : ℕ → ℝ,
      (∀ w, 0 ≤ r w) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
        (∀ n j, θ n j ∈ Set.Icc ell L) → ∀ D : Matrix (Fin w) (Fin w) ℂ, ∀ q : ℕ, 0 < q →
        (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
          {x | ‖Matrix.det (fun i j : Fin w => ((θ i.val j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j)‖ <
            Real.exp (-C * q * ((w : ℝ) + graphLogVolume D))} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (w : ℝ)) / w) + r w) := by
  obtain ⟨K⟩ := finite_family_original_determinant_constants laws hell hL
  let B := L ^ 2
  let Cd := chronologicalDeterminantCost K.projectionRadius K.scalarRadius K.entryRadius (B + 2)
  let A := 3 / (1 - Real.exp (-K.projectionRadius))
  let P := Real.exp ((greedyExponentialParameter K.entryProbability /
    (1 - greedyExponentialParameter K.entryProbability * K.entryProbability)) *
      (K.entryProbability / (1 - K.entryProbability)))
  let d := Real.log (greedyExponentialParameter K.entryProbability) / 4
  let S := K.scalarBudget * Real.sqrt 2
  let C := Cd + A + P + S + 1
  let c := min K.projectionRadius d
  let r := noiseEnergyFailureBudget laws B
  have hB : 0 ≤ B := sq_nonneg L
  have hd : 0 < d := div_pos
    (Real.log_pos (greedyExponentialParameter_bounds K.entryProbability_pos K.entryProbability_lt_one).1) (by norm_num)
  have hCd : 0 < Cd := chronologicalDeterminantCost_pos _ _ _ (by dsimp only [B]; positivity)
  have hA : 0 < A := by
    have hExp : Real.exp (-K.projectionRadius) < 1 := Real.exp_lt_one_iff.mpr (by linarith [K.projectionRadius_pos])
    exact div_pos (by norm_num) (sub_pos.mpr hExp)
  have hP : 0 < P := Real.exp_pos _
  have hS : 0 < S := mul_pos K.scalarBudget_pos (Real.sqrt_pos.mpr (by norm_num))
  have hC : 0 < C := by dsimp only [C]; linarith
  have hCOne : 1 ≤ C := by dsimp only [C]; linarith
  have hCdet : Cd ≤ C := by dsimp only [C]; linarith
  have hCTail : A + P ≤ C := by dsimp only [C]; linarith
  have hCScalar : S ≤ C := by dsimp only [C]; linarith
  have hc : 0 < c := lt_min K.projectionRadius_pos hd
  refine ⟨C, c, hC, hc, r, (fun w => noiseEnergyFailureBudget_nonneg laws hB w),
    noiseEnergyFailureBudget_tendsto_zero laws B, ?_⟩
  have hRaw := original_determinant_lower_tail K.entry_concentration K.entryRadius_pos K.entryProbability_pos
    K.entryProbability_lt_one K.projection_concentration K.projectionRadius_pos K.projectionRadius_le_one
    K.scalar_concentration K.scalarRadius_pos K.scalarBudget_pos.le hB
  filter_upwards [hRaw, eventually_ge_atTop (16 : ℕ)] with w hRaw hw16
  intro tags θ hθ D q hq
  have hw : 0 < w := by omega
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))
  apply le_min (measureReal_le_one (μ := ν))
  by_cases hSmall : 4 * q ≤ w
  · have hqw : q ≤ w := by omega
    have hθB : ∀ n j, θ n j ^ 2 ≤ B := by
      intro n j
      have hNonneg := hell.le.trans (hθ n j).1
      exact (sq_le_sq₀ hNonneg hL.le).mpr (hθ n j).2
    have hSub : {x : Fin w → Fin w → ℝ |
        ‖Matrix.det (fun i j : Fin w => ((θ i.val j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j)‖ <
          Real.exp (-C * q * ((w : ℝ) + graphLogVolume D))} ⊆
      {x | ‖Matrix.det (fun i j : Fin w => ((θ i.val j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j)‖ <
          Real.exp (-Cd * q * ((w : ℝ) + graphLogVolume D))} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      apply lt_of_lt_of_le hx
      apply Real.exp_le_exp.mpr
      have hScale : 0 ≤ (q : ℝ) * ((w : ℝ) + graphLogVolume D) := by
        exact mul_nonneg hq0 (add_nonneg (Nat.cast_nonneg _) (graphLogVolume_nonneg D))
      have h := mul_le_mul_of_nonneg_right hCdet hScale
      nlinarith
    apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    apply (hRaw tags θ hθ hθB D q hq hSmall).trans
    have hError := chronological_error_budget_bound hw hqw K.projectionRadius_pos.le hd.le hA.le hP.le K.scalarBudget_pos.le
      (r := r w)
    change A * Real.exp (-K.projectionRadius * q) + (P * Real.exp (-d * w) + r w +
      (q : ℝ) * K.scalarBudget / Real.sqrt (sparseMinorDimension w)) ≤ _
    apply hError.trans
    have hTail := mul_le_mul_of_nonneg_right hCTail (Real.exp_pos (-c * q)).le
    have hScalar := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCScalar hq0)
      (Real.sqrt_nonneg ((1 + Real.log (w : ℝ)) / w))
    dsimp only [c, S] at hTail hScalar ⊢
    nlinarith
  · have hLarge := large_q_scalar_budget_at_least_one hw16 (by omega : w ≤ 4 * q)
    have hr : 0 ≤ r w := noiseEnergyFailureBudget_nonneg laws hB w
    have hMultiply := mul_le_mul_of_nonneg_right hCOne
      (mul_nonneg hq0 (Real.sqrt_nonneg ((1 + Real.log (w : ℝ)) / w)))
    have hExponential : 0 ≤ C * Real.exp (-c * q) := mul_nonneg hC.le (Real.exp_pos _).le
    apply (measureReal_le_one (μ := ν)).trans
    nlinarith

end PeriodicBands
