module

public import NHBandPoisson.RevisedCoreShiftRate
public import NHBandPoisson.RevisedCoreBlockCompare
public import NHBandPoisson.RevisedCoreBlockMean
public import NHBandPoisson.RevisedCoreEndpoint

/-! Stronger version of the completed-column comparison. The numerator
and denominator are single blocks of the actual deleted-row kernel.
The initial ratio reduction in the endpoint argument now applies
without any conditional estimate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {N : ℕ} {w : ℂ} {c : ℝ}
local notation "μ" => (openMatrixLaw W n)

theorem revisedCore_block_shift_both (hW : 4 ≤ W) (hn : 2 ≤ n) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hp : revisedCorePrice N ≤ ENNReal.ofReal (1/16384))
    (hc : 0 < c) (hc' : c ≤ 1/4)
    (i : Site W n) (hi : revisedCoreEnd i.1) (k : Fin n) (B : ℝ≥0∞)
    (hdir : ∀ a : Fin n, μ {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤ B) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i k (revisedCoreCompletion w X)) ∂μ) ≤
      ENNReal.ofReal (revisedCoreTransferCost N c) * (ENNReal.ofReal (revisedCoreTransferCost N c) *
      ((∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i k (shiftedBandMatrix X w) +
        (revisedCoreBlockQuot i k (shiftedBandMatrix X w))^(3/2:ℝ)) ∂μ) +
        ENNReal.ofReal ((W:ℝ)^2) * B)) := by
  have test : RevisedCoreShiftTest i w N c (revisedCoreBlockQuot i k) :=
    ⟨fun T ↦ 0 < Real.sqrt (blockMass (T⁻¹.col i) i.1),measurable_revisedCoreBlockQuot i k,
      revisedCoreBlockQuot_nonneg i k,fun a ↦ ae_revisedCore_block_source_pos (by omega) i a w,
      fun a ↦ revisedCore_block_column_compare hW hw hN hp hc hc' i a k⟩
  exact test.both hW hn hi B hdir

theorem revisedCore_endpoint_ratio : RevisedCoreEndpointRatio := by
  intro δ hδ hδ'
  obtain ⟨A,hA,h⟩ := revisedCore_ordinary_block_mean hδ hδ'
  obtain ⟨c₀,⟨hc₀,_⟩,b,hb,hB⟩ := direction_open_max_exponential hδ hδ'.le
  let c := min c₀ (1/4)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := min_le_right _ _
  obtain ⟨N,hN,hp⟩ := revisedCore_choose_price
  let K := revisedCoreTransferCost N c
  have hK : 0 < K := revisedCoreTransferCost_pos hN hc (by linarith)
  let d := min (1/32 : ℝ) (b/2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨K*(K*(A+1)),by positivity,d,hd,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and (hB.and
    ((revisedCore_absorb_polynomial 2 1 (by positivity : 0<b/2)).and (eventually_ge_atTop 4))))
  refine ⟨M,?_⟩
  intro W n hM' _ hL hL' w hz i hi k
  obtain ⟨hW,he,hsize,hw⟩ := hM W hM'
  have hn : 2 ≤ n := by omega
  have hwp : 0 < (W:ℝ) := by positivity
  rw [one_mul] at hsize
  have hlen : (n:ℝ) ≤ Real.exp (b*W) := by
    refine (le_trans (by exact_mod_cast hL') hsize).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hwp.le)
  have hu (a : Fin n) :
      openMatrixLaw W n {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
    refine le_trans (measure_mono ?_) (he n hL hlen w hz i)
    exact fun _ h ↦ ⟨a,lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) 1) h⟩
  have hl' : (openBlockDistance i.1 k:ℝ) ≤ (W:ℝ)^2 := by
    exact_mod_cast (show openBlockDistance i.1 k ≤ W^2 by unfold openBlockDistance; omega)
  refine le_trans ?_ (revisedCore_shift_rate hwp (Nat.cast_nonneg _) hl' hA hd
    (min_le_left _ _) (min_le_right _ _) hK hsize)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (hW n hn hL' w hz i k) le_rfl) zero_le) zero_le)
  refine le_trans ?_ (revisedCore_block_shift_both hw hn (le_trans hz (sub_le_self _ hδ.le))
    hN hp hc hc' i hi k _ hu)
  exact le_of_eq (lintegral_congr_ae ((ae_revisedCoreBlockQuot_completion
    (by omega) w i k).mono fun _ h ↦ congrArg ENNReal.ofReal h.symm))

end NHBandPoisson

