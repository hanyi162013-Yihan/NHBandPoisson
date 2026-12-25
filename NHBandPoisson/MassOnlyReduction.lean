module

public import NHBandPoisson.CoordinateTail

/-! Only the log block-mass tail remains in the intensity reduction of Theorem 1.1. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem rightEigenpairIntensity_coordinateShare_le_exp (hW : 0 < W) (i : Site W ℓ)
    {s : Set ℂ} (hs : MeasurableSet s) {h : ℝ} (hh : 0 ≤ h) :
    rightEigenpairIntensity W ℓ (s ×ˢ coordinateShareMarks i h) ≤
      ENNReal.ofReal (Real.exp (-(((W : ℝ) - 1) * h))) * spectralMarginal W ℓ s := by
  by_cases hh₁ : h < 1
  · cases W with
    | zero => omega
    | succ n =>
      apply (rightEigenpairIntensity_coordinateShare_le i.1 i.2 hs hh hh₁).trans
      apply mul_le_mul_of_nonneg_right _ zero_le
      apply ENNReal.ofReal_le_ofReal
      have he : (1 - h) ^ n ≤ (Real.exp (-h)) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hh₁.le) (Real.one_sub_le_exp_neg h) n
      rw [← Real.exp_nat_mul] at he
      simpa [Nat.cast_succ, add_sub_cancel_right, mul_neg, Nat.succ_eq_add_one] using he
  · let T := s ×ˢ coordinateShareMarks i h
    have hT : MeasurableSet T := hs.prod (measurableSet_coordinateShareMarks i h)
    have hz : ∀ᵐ p ∂rightEigenpairIntensity W ℓ, p ∉ T := by
      apply ae_rightEigenpairIntensity_of_lineProjector hW hT.compl
      intro z v _
      rintro ⟨_, hp⟩
      change h * markedBlockMass (lineProjector v) i.1 < (lineProjector v i i).re at hp
      rw [markedBlockMass_lineProjector, lineProjector_apply_diag] at hp
      have hle : ‖v i‖ ^ 2 ≤ blockMass v i.1 := by
        have hh := Finset.single_le_sum (f := fun a : Fin W ↦ ‖v (i.1, a)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.2)
        simpa only [blockMass, Prod.mk.eta] using hh
      exact hp.not_ge (hle.trans (le_mul_of_one_le_left (le_trans (sq_nonneg _) hle) (le_of_not_gt hh₁)))
    change rightEigenpairIntensity W ℓ T ≤ _
    have hzero : rightEigenpairIntensity W ℓ T = 0 := by
      simpa [ae_iff] using hz
    rw [hzero]
    exact zero_le

/-- A union bound across the sites of a uniformly marked eigenline. -/
theorem rightEigenpairIntensity_allCoordinateShares_le (hW : 0 < W) (hℓ : 0 < ℓ)
    {s : Set ℂ} (hs : MeasurableSet s) {h : ℝ} (hh : 0 ≤ h) :
    rightEigenpairIntensity W ℓ (s ×ˢ (⋃ i : Site W ℓ, coordinateShareMarks i h)) ≤
      ((W * ℓ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(((W : ℝ) - 1) * h))) := by
  let c := ENNReal.ofReal (Real.exp (-(((W : ℝ) - 1) * h)))
  let : IsProbabilityMeasure (spectralMarginal W ℓ) := isProbabilityMeasure_spectralMarginal hW hℓ
  rw [show s ×ˢ (⋃ i : Site W ℓ, coordinateShareMarks i h) =
    ⋃ i, s ×ˢ coordinateShareMarks i h by
      ext p
      simp only [Set.mem_prod, Set.mem_iUnion]
      constructor
      · rintro ⟨hp, i, hi⟩
        exact ⟨i, hp, hi⟩
      · rintro ⟨i, hp, hi⟩
        exact ⟨hp, i, hi⟩]
  calc
    _ ≤ ∑' i : Site W ℓ, rightEigenpairIntensity W ℓ (s ×ˢ coordinateShareMarks i h) :=
      measure_iUnion_le _
    _ ≤ ∑' _i : Site W ℓ, c := by
      apply ENNReal.tsum_le_tsum
      intro i
      refine (rightEigenpairIntensity_coordinateShare_le_exp hW i hs hh).trans ?_
      exact (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one c)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]

/-- At the logarithmic coordinate threshold the coordinate contribution can
have arbitrarily high polynomial decay, uniformly in the spectral restriction. -/
theorem rightEigenpairIntensity_allCoordinateShares_le_rpow (hW : 2 ≤ W) (hℓ : 0 < ℓ)
    {s : Set ℂ} (hs : MeasurableSet s) {E C : ℝ} (hE : 0 ≤ E) (hC : 2 * (E + 1) ≤ C) :
    rightEigenpairIntensity W ℓ
      (s ×ˢ (⋃ i : Site W ℓ, coordinateShareMarks i (coordinateScale C W ℓ))) ≤
      ENNReal.ofReal (((W * ℓ : ℕ) : ℝ) ^ (-E)) := by
  have hw : 0 < W := (by decide : 0 < 2).trans_le hW
  let N : ℝ := (W * ℓ : ℕ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hw hℓ)
  have hlog : 0 ≤ Real.log N := by
    apply Real.log_nonneg
    change (1 : ℝ) ≤ ((W * ℓ : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hw hℓ)
  have hCr : 0 ≤ C := by linarith
  have hWr : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hWr₀ : (0 : ℝ) < W := by positivity
  have hc : 0 ≤ coordinateScale C W ℓ := div_nonneg (mul_nonneg hCr hlog) hWr₀.le
  have hq : (E + 1) * Real.log N ≤ ((W : ℝ) - 1) * coordinateScale C W ℓ := by
    change _ ≤ ((W : ℝ) - 1) * (C * Real.log N / (W : ℝ))
    rw [← mul_div_assoc, le_div_iff₀ hWr₀]
    have he : (E + 1) * W ≤ ((W : ℝ) - 1) * C := calc
      _ ≤ ((W : ℝ) - 1) * (2 * (E + 1)) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by linarith)
    calc
      _ = ((E + 1) * W) * Real.log N := by ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he hlog
  refine (rightEigenpairIntensity_allCoordinateShares_le hw hℓ hs hc).trans ?_
  rw [← ENNReal.ofReal_natCast (W * ℓ), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change N * Real.exp (-(((W : ℝ) - 1) * coordinateScale C W ℓ)) ≤ N ^ (-E)
  calc
    _ ≤ N * Real.exp (-(E + 1) * Real.log N) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hN.le
    _ = _ := by
      rw [mul_comm (-(E + 1)), ← Real.rpow_def_of_pos hN]
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1
      ring

/-- The marked projector has a pair of block masses with a ratio above the threshold. -/
def massRangeMarks (r : ℝ) : Set (BandMatrix W ℓ) :=
  ⋃ b : Fin ℓ, ⋃ c : Fin ℓ, {P | Real.exp r * markedBlockMass P c < markedBlockMass P b}

theorem ae_markedBlockMass_nonneg (hW : 0 < W) (b : Fin ℓ) :
    ∀ᵐ p ∂rightEigenpairIntensity W ℓ, 0 ≤ markedBlockMass p.2 b := by
  apply ae_rightEigenpairIntensity_of_lineProjector hW
    (measurableSet_le measurable_const ((continuous_markedBlockMass b).measurable.comp measurable_snd))
  intro _ v _
  change 0 ≤ markedBlockMass (lineProjector v) b
  rw [markedBlockMass_lineProjector]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem rightEigenpairIntensity_massRange_mono (hW : 0 < W)
    (s : Set ℂ) {r R : ℝ} (h : r ≤ R) :
    rightEigenpairIntensity W ℓ (s ×ˢ massRangeMarks R) ≤
      rightEigenpairIntensity W ℓ (s ×ˢ massRangeMarks r) := by
  have hpos : ∀ᵐ p ∂rightEigenpairIntensity W ℓ, ∀ b, 0 ≤ markedBlockMass p.2 b := by
    rw [ae_all_iff]
    exact ae_markedBlockMass_nonneg hW
  refine measure_mono_ae ?_
  filter_upwards [hpos] with p hp hp'
  rcases hp' with ⟨hz, hb⟩
  rcases Set.mem_iUnion.1 hb with ⟨b, hb⟩
  rcases Set.mem_iUnion.1 hb with ⟨c, hc⟩
  refine ⟨hz, Set.mem_iUnion.2 ⟨b, Set.mem_iUnion.2 ⟨c, ?_⟩⟩⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (hp c)).trans_lt hc

/-- Finite mass-range concentration, expressed directly under the joint intensity. -/
def FiniteIntensityMassRangeEstimate (a : ℝ) : Prop :=
  ∀ δ E : ℝ, 0 < δ → δ < 1 → 0 < E →
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧
      ∀ W ℓ : ℕ, W₀ ≤ W → 1 ≤ W → 4 ≤ ℓ → ℓ ≤ W →
        rightEigenpairIntensity W ℓ
          (bulk δ ×ˢ massRangeMarks (logMassScaleWithQuadratic a C W ℓ)) ≤
            ENNReal.ofReal (((W * ℓ : ℕ) : ℝ) ^ (-E))

/-- The coordinate estimate is supplied by unitary invariance.  This implication
requires just the finite mass-range estimate for the true marked eigenline. -/
theorem theorem1_1_of_finiteIntensityMassRangeEstimate {a : ℝ} (ha : 0 ≤ a)
    (h : FiniteIntensityMassRangeEstimate a) : Theorem1_1 := by
  apply theorem1_1_of_finiteIntensityProfileEstimateWithQuadratic a
  intro δ D hδ hδ₁ hD
  let E := D + 2
  have hE : 0 < E := by dsimp [E]; linarith
  obtain ⟨C₀, W₀, hC₀, hmass⟩ := h δ E hδ hδ₁ hE
  let C := C₀ + 2 * (E + 1)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, max W₀ 2, hC, ?_⟩
  intro W ℓ hW₀ hW hℓ hℓW
  have hW₂ : 2 ≤ W := (le_max_right W₀ 2).trans hW₀
  have hℓ₀ : 0 < ℓ := (by decide : 0 < 4).trans_le hℓ
  let N : ℝ := (W * ℓ : ℕ)
  have hN₂ : 2 ≤ N := by
    change (2 : ℝ) ≤ ((W * ℓ : ℕ) : ℝ)
    exact_mod_cast hW₂.trans (Nat.le_mul_of_pos_right W hℓ₀)
  have hN : 0 < N := by linarith
  have hm : logMassScaleWithQuadratic a C₀ W ℓ ≤ logMassScaleWithQuadratic a C W ℓ := by
    unfold logMassScaleWithQuadratic
    refine mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) ?_
    have ht : 0 ≤ Real.sqrt (N * Real.log N) / (W : ℝ) := by positivity
    exact add_nonneg ht (mul_nonneg ha (sq_nonneg _))
  have hbulk : MeasurableSet (bulk δ) := (isCompact_bulk δ).isClosed.measurableSet
  let r := logMassScaleWithQuadratic a C W ℓ
  let q := coordinateScale C W ℓ
  change rightEigenpairIntensity W ℓ (badEigenpairMarks δ r q) ≤ _
  rw [show badEigenpairMarks (W := W) (ℓ := ℓ) δ r q =
    (bulk δ ×ˢ massRangeMarks r) ∪ (bulk δ ×ˢ (⋃ i : Site W ℓ, coordinateShareMarks i q)) by
      ext p
      exact and_or_left]
  calc
    _ ≤ rightEigenpairIntensity W ℓ (bulk δ ×ˢ massRangeMarks r) +
        rightEigenpairIntensity W ℓ (bulk δ ×ˢ (⋃ i : Site W ℓ, coordinateShareMarks i q)) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (N ^ (-E)) + ENNReal.ofReal (N ^ (-E)) := by
      apply add_le_add
      · exact (rightEigenpairIntensity_massRange_mono hW (bulk δ) hm).trans
          (hmass W ℓ ((le_max_left W₀ 2).trans hW₀) hW hℓ hℓW)
      · exact rightEigenpairIntensity_allCoordinateShares_le_rpow hW₂ hℓ₀ hbulk hE.le
          (by dsimp [C]; linarith)
    _ ≤ ENNReal.ofReal (N ^ (-(D + 1))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = 2 * N ^ (-E) := by ring
        _ ≤ N * N ^ (-E) := mul_le_mul_of_nonneg_right hN₂ (by positivity)
        _ = _ := by
          nth_rw 1 [← Real.rpow_one N]
          rw [← Real.rpow_add hN]
          congr 1
          dsimp [E]
          ring

end NHBandPoisson
