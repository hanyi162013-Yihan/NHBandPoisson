module

public import NHBandPoisson.RevisedCoreShiftRefresh
public import NHBandPoisson.RevisedCoreSourceIntegral

/-! Reintroduce the two end shifts in order. The source window
controls the first change deterministically. The second change is
tested in the ordinary resolvent distribution. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {N : ℕ} {w : ℂ} {c : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

set_option maxHeartbeats 650000 in
theorem RevisedCoreShiftTest.both (hW : 4 ≤ W) (hn : 2 ≤ n)
    {i : Site W n} (hi : revisedCoreEnd i.1) {q : BandMatrix W n → ℝ}
    (test : RevisedCoreShiftTest i w N c q) (B : ℝ≥0∞)
    (hdir : ∀ a : Fin n, μ {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤ B) :
    (∫⁻ X, ENNReal.ofReal (q (revisedCoreCompletion w X)) ∂μ) ≤
      ENNReal.ofReal (revisedCoreTransferCost N c) * (ENNReal.ofReal (revisedCoreTransferCost N c) *
      ((∫⁻ X, ENNReal.ofReal (q (shiftedBandMatrix X w) +
        (q (shiftedBandMatrix X w))^(3/2:ℝ)) ∂μ) +
        ENNReal.ofReal ((W:ℝ)^2) * B)) := by
  have hW' : 0 < W := by omega
  obtain ⟨a,ha,he⟩ := revisedCore_other_end hn i hi
  let U := {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)}
  have hU : MeasurableSet U := measurableSet_lt measurable_const
    ((measurable_directionEnergy w).comp (measurable_directionColumn E i a w))
  have hpos := test.supported a
  have hₚ := ae_revisedCorePartialShift hW' i a w
  have hd := hₚ.mono fun _ h ↦ h.1
  have h₀ := revisedCore_shift_refresh test i.1
    (revisedCoreCompletion w) (revisedCorePartialShift a w)
    (measurable_revisedCoreCompletion W n w) (measurable_revisedCorePartialShift a w)
    (ae_revisedCoreCompletion_det hW' w) hd (hₚ.mono fun _ h ↦ h.2)
    (revisedCore_first_refresh i a ha he w) (revisedCore_first_shift i a ha w)
    hpos.1 ∅ MeasurableSet.empty (fun _ _ ↦ Or.inl rfl)
  simp only [revisedCorePayment,indicator_empty,add_zero] at h₀
  have h₁ := revisedCore_shift_refresh test a
    (revisedCorePartialShift a w) (fun X ↦ shiftedBandMatrix X w)
    (measurable_revisedCorePartialShift a w) (continuous_shiftedBandMatrix w).measurable hd
    (ae_open_shiftedBandMatrix_det_ne_zero hW' w)
    ((directionReference_open hW' i a w).mono fun _ h ↦ ⟨h.1,h.2.2⟩)
    (revisedCore_second_refresh a w) (revisedCore_second_shift a w)
    hpos.2 U hU (fun _ h ↦ Or.inr (le_of_not_gt h))
  refine h₀.trans (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left ?_ zero_le)) zero_le)
  exact (revisedCore_payment_le μ W (fun X ↦ q (shiftedBandMatrix X w))
    (test.measurable.comp (continuous_shiftedBandMatrix w).measurable)
    (fun _ ↦ test.nonneg _) U hU).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdir a) zero_le))

theorem revisedCore_shift_both (hW : 4 ≤ W) (hn : 2 ≤ n) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hp : revisedCorePrice N ≤ ENNReal.ofReal (1/16384))
    (hc : 0 < c) (hc' : c ≤ 1)
    (i : Site W n) (hi : revisedCoreEnd i.1) (k : Fin n) (B : ℝ≥0∞)
    (hdir : ∀ a : Fin n, μ {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤ B) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (revisedCoreCompletion w X)) ∂μ) ≤
      ENNReal.ofReal (revisedCoreTransferCost N c) * (ENNReal.ofReal (revisedCoreTransferCost N c) *
      ((∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (shiftedBandMatrix X w) +
        (revisedCoreWindowQuot i k (shiftedBandMatrix X w))^(3/2:ℝ)) ∂μ) +
        ENNReal.ofReal ((W:ℝ)^2) * B)) := by
  have test : RevisedCoreShiftTest i w N c (revisedCoreWindowQuot i k) :=
    ⟨fun T ↦ 0 < ‖revisedCoreInverseWindow i i.1 T‖,measurable_revisedCoreWindowQuot i k,
      revisedCoreWindowQuot_nonneg i k,fun a ↦ ae_revisedCore_source_pos (by omega) i a w,
      fun a ↦ revisedCore_shift_column_compare hW hw hN hp hc hc' i a k⟩
  exact test.both hW hn hi B hdir

end NHBandPoisson

