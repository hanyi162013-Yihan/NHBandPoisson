module

public import NHBandPoisson.PoissonProbeLogExchange
public import NHBandPoisson.PoissonProbeTransfer

/-! Section 7.2. The logarithmic moment at a single point, uniformly in
the center and test point, implies the derivative supremum estimate.
The area of the outer disk cancels the submean normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

/-- Section 7.2, Step 3, on the open paths in the slow regime. -/
def PoissonProbeLogBound : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ,
    ∀ W n : ℕ, W₀ ≤ W → 1 ≤ W → W ≤ n → n ≤ W ^ 2 →
    ∀ z ∈ bulk δ, ∀ u ∈ bulk δ,
      (∑ i, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i
        (poissonProbeLogAverage (W := W) (n := n) i u) z) ≤ ENNReal.ofReal (C * ((W*n:ℕ):ℝ))

private theorem poissonProbeLog_area {ρ A C η m : ℝ} (hρ : 0 < ρ) (hA : 1 < A)
    (hC : 0 < C) (hη : 0 < η) (hm : 0 ≤ m) (h : 32 * C ≤ 3 * η * Real.log A) :
    (ENNReal.ofReal ((3 * Real.pi * ρ ^ 2 / 8) * Real.log A))⁻¹ *
      (ENNReal.ofReal (C * m) * volume (ball (0:ℂ) (2 * ρ))) ≤ ENNReal.ofReal (η * m) := by
  have hl := Real.log_pos hA
  rw [mul_comm,← div_eq_mul_inv,ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))) (Or.inl ENNReal.ofReal_ne_top),
    complexVolume_ball_eq_ofReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith only [mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ m * Real.pi * ρ ^ 2)]

private theorem poissonProbeLog_ball {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hW : 1 ≤ W) (hn : W ≤ n) (hw : 16 * α / δ ≤ W)
    {z : ℂ} (hz : z ∈ bulk δ) :
    ball z (2 * poissonProbeRadius W n α) ⊆ bulk (δ/2) := by
  let t := Real.sqrt ((W*n:ℕ):ℝ)
  have hw' : (W:ℝ) ≤ t := by
    unfold t
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hw'
  have h := unfolded_closedBall_subset_bulk hδ hδ'.le ht (u := 0) (r := 2 * α) hz (by
    rw [norm_zero,zero_add,div_le_iff₀ ht]
    linarith [(div_le_iff₀ hδ).mp (hw.trans hw')])
  simpa only [zero_div, add_zero,poissonProbeRadius,t,mul_div_assoc] using
    ball_subset_closedBall.trans h

theorem poissonProbeSupTail_of_log (h : PoissonProbeLogBound) : PoissonProbeSupTail := by
  intro δ hδ hδ' η hη α hα A₀ _
  obtain ⟨C,hC,N,hC'⟩ := h (δ/2) (by positivity) (by linarith)
  obtain ⟨M,hM⟩ := exists_nat_gt (16 * α / δ)
  obtain ⟨A,hA₀,hA,hlog⟩ := ((eventually_ge_atTop A₀).and
    ((eventually_gt_atTop (1:ℝ)).and (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (32 * C / (3 * η)))))).exists
  have hlog' : 32 * C ≤ 3 * η * Real.log A := by
    rw [mul_comm (3 * η)]
    exact (div_le_iff₀ (by positivity)).mp hlog
  refine ⟨A,hA₀,max M N,?_⟩
  intro W n hw hW hn hn'
  have hn₀ := hW.trans hn
  let ρ := poissonProbeRadius W n α
  have hρ : 0 < ρ := by unfold ρ poissonProbeRadius; positivity
  refine ⟨fun i ↦ poissonProbeLogCost i ρ A,
    fun i ↦ measurable_poissonProbeLogCost i _ _,fun i q _ ↦
      poissonProbeSupEvent_le_logCost hW i hρ hA q,?_⟩
  intro z hz
  have hwm : 16 * α / δ ≤ W := hM.le.trans (by exact_mod_cast (show M ≤ W by omega))
  have hsub := poissonProbeLog_ball hδ hδ' hW hn hwm hz
  exact (poissonProbeLogCost_sum_le _ ρ A z _ (fun u hu ↦
    hC' W n (by omega) hW hn hn' z (show ‖z‖ ^ 2 ≤ 1 - δ/2 from
      le_trans (show ‖z‖ ^ 2 ≤ 1 - δ from hz) (by linarith))
      u (hsub hu))).trans (poissonProbeLog_area hρ hA hC hη (by positivity) hlog')

theorem openNearMultipleHit_of_log_bound (h : PoissonProbeLogBound)
    (ht : PoissonOpenDerivativeTail) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenNearMultipleHit δ :=
  openNearMultipleHit_of_derivative_bounds (poissonProbeSupTail_of_log h) ht hδ hδ'

end NHBandPoisson

