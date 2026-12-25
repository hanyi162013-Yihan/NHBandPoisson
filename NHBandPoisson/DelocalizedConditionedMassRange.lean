module

public import NHBandPoisson.DelocalizedQuadraticBiasScale
public import NHBandPoisson.ConditionedPolynomialFailure

/-! The explicit mass-range estimate transfers to conditioned bulk
eigenlines with a dimension-dependent block-flatness threshold. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem rightEigenpairIntensity_bulkFlatnessFailure_le_massRange {W L : ℕ}
    (hW : 0 < W) (hL : 4 ≤ L) (δ r : ℝ) (hr : 0 ≤ r) :
    rightEigenpairIntensity W L
      (Prod.fst ⁻¹' bulk δ ∩ markedBlockFlatnessFailure (Real.exp r - 1) W L) ≤
      rightEigenpairIntensity W L (bulk δ ×ˢ massRangeMarks r) := by
  apply measure_mono_ae
  filter_upwards [ae_rightEigenpairIntensity_positiveBlockProjector hW hL] with p hp hBad
  refine ⟨hBad.1, ?_⟩
  by_contra hn
  obtain ⟨v, hv, hP⟩ := hp.1
  have hRat (b c : Fin L) : blockMass v b ≤ Real.exp r * blockMass v c := by
    apply le_of_not_gt
    intro h
    apply hn
    have hM : Real.exp r * markedBlockMass p.2 c < markedBlockMass p.2 b := by
      rw [← hP, markedBlockMass_lineProjector, markedBlockMass_lineProjector]
      exact h
    exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, hM⟩⟩
  have hv' : totalMass v = 1 := hv
  have hF := relativeBlockError_le_of_flatLogMass hv' ((flatLogMass_iff_ratios hv' r).mpr hRat)
    (by omega : 0 < L)
  obtain ⟨b, hb⟩ := hBad.2
  have hq := (relativeBlockError_le_iff (sub_nonneg.mpr (Real.one_le_exp hr))).mp hF b
  change Real.exp r - 1 < |(L : ℝ) * markedBlockMass p.2 b - 1| at hb
  rw [← hP, markedBlockMass_lineProjector] at hb
  exact (not_lt_of_ge hq) hb

set_option maxHeartbeats 1800000 in
theorem exists_delocalizedBlockMassTolerance_for_conditionedRingEigenline (W L : ℕ → ℕ)
    (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hScale : Tendsto (fun n ↦ ((W n : ℝ) + 1) ^ 2 /
      (((((W n + 1) * L n) : ℕ) : ℝ) * Real.log (((((W n + 1) * L n) : ℕ) : ℝ)))) atTop atTop)
    {E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))} (hE : ∀ n, MeasurableSet (E n))
    (hBulk : ∀ n, E n ⊆ Prod.fst ⁻¹' bulk δ)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hFloor : ∀ᶠ n in atTop, c * (((((W n + 1) * L n) : ℕ) : ℝ)) ^ (-A) ≤
      (rightEigenpairIntensity (W n + 1) (L n)).real (spectralAndBlockMasses ⁻¹' E n)) :
    ∃ C > 0, Tendsto (fun n ↦ (cond (rightEigenpairIntensity (W n + 1) (L n))
        (spectralAndBlockMasses ⁻¹' E n)).real
        (markedBlockFlatnessFailure (delocalizedBlockMassTolerance C (W n + 1) (L n)) (W n + 1) (L n)))
      atTop (𝓝 0) := by
  let μ n := rightEigenpairIntensity (W n + 1) (L n)
  let N n := (((((W n + 1) * L n) : ℕ) : ℝ))
  let S n := spectralAndBlockMasses (W := W n + 1) (L := L n) ⁻¹' E n
  obtain ⟨C, W₀, hC, hT⟩ := finiteIntensityMassRangeEstimate_of_prefactorComparison
    polynomialRingPrefactorComparison δ (A + 1) hδ hδ' (by linarith)
  let B n := markedBlockFlatnessFailure (delocalizedBlockMassTolerance C (W n + 1) (L n)) (W n + 1) (L n)
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hN₀ n : 0 < N n := by
    dsimp [N]
    exact_mod_cast Nat.mul_pos (Nat.succ_pos (W n)) (by have := hL n; omega : 0 < L n)
  refine ⟨C, hC, tendsto_cond_real_zero_of_polynomial_bounds μ N hNr hN₀
    (fun n ↦ measurable_spectralAndBlockMasses (hE n)) (C := 1) zero_le_one hc ?_ hFloor⟩
  have hW := tendsto_widthMinusOne_of_delocalizedBlockScale W L hN hScale
  have hR := tendsto_blockCount_div_width_of_delocalizedBlockScale W L hN hScale
  filter_upwards [hW.eventually_ge_atTop W₀, hR.eventually_le_const zero_lt_one] with n hWn hRn
  have hWpos : 0 < W n + 1 := Nat.succ_pos _
  have hR' : L n ≤ W n + 1 := by
    have hP : (0 : ℝ) < (W n : ℝ) + 1 := by positivity
    have h := (div_le_one hP).mp hRn
    exact_mod_cast (show (L n : ℝ) ≤ ((W n + 1 : ℕ) : ℝ) from by simpa only [Nat.cast_add, Nat.cast_one] using h)
  let r := logMassScaleWithQuadratic 1 C (W n + 1) (L n)
  have hr : 0 ≤ r := by unfold r logMassScaleWithQuadratic; positivity
  have hSub : S n ∩ B n ⊆ Prod.fst ⁻¹' bulk δ ∩ B n := fun e he ↦ ⟨hBulk n he.1, he.2⟩
  have hTail := (measure_mono hSub).trans ((rightEigenpairIntensity_bulkFlatnessFailure_le_massRange
    hWpos (hL n) δ r hr).trans (hT _ _ (hWn.trans (Nat.le_succ _)) hWpos (hL n) hR'))
  rw [one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg (hN₀ n).le _))

end NHBandPoisson
