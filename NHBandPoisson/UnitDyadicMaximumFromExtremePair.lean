module

public import NHBandPoisson.SwitchExtremePairScaling
public import NHBandPoisson.BulkGrowingCountNormalizedSwitchBridgeMaximum
public import NHBandPoisson.BandSwitchEmpiricalCDF
public import NHBandPoisson.PoissonSwitchEmpiricalCDF

/-! The larger signed maximum is the maximal absolute discrepancy. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem unitDyadicAbsSup_eq_max_extremePair {g : unitInterval → ℝ}
    (hB : ∃ M : ℝ, ∀ t, |g t| ≤ M) :
    unitDyadicAbsSup g = max (unitDyadicExtremePair g).1 (unitDyadicExtremePair g).2 := by
  obtain ⟨M,hM⟩ := hB
  let P := ⨆ (m : ℕ) (i : Fin (2^m+1)), ENNReal.ofReal (max 0 (g (unitDyadicGrid m i)))
  let N := ⨆ (m : ℕ) (i : Fin (2^m+1)), ENNReal.ofReal (max 0 (-g (unitDyadicGrid m i)))
  have hPB : P ≤ ENNReal.ofReal M := iSup_le fun m ↦ iSup_le fun i ↦
    ENNReal.ofReal_le_ofReal ((max_le (abs_nonneg _) (le_abs_self _)).trans (hM (unitDyadicGrid m i)))
  have hNB : N ≤ ENNReal.ofReal M := iSup_le fun m ↦ iSup_le fun i ↦
    ENNReal.ofReal_le_ofReal ((max_le (abs_nonneg _) (neg_le_abs _)).trans (hM (unitDyadicGrid m i)))
  have hP : P ≠ ∞ := (hPB.trans_lt ENNReal.ofReal_lt_top).ne
  have hN : N ≠ ∞ := (hNB.trans_lt ENNReal.ofReal_lt_top).ne
  have he (x : ℝ) : ENNReal.ofReal |x| =
      ENNReal.ofReal (max 0 x) ⊔ ENNReal.ofReal (max 0 (-x)) := by
    rcases le_total 0 x with h | h
    · have hn := neg_nonpos.mpr h
      simp [abs_of_nonneg h,max_eq_right h,max_eq_left hn]
    · have hn := neg_nonneg.mpr h
      simp [abs_of_nonpos h,max_eq_left h,max_eq_right hn]
  have hSup : unitDyadicAbsSup g = (P ⊔ N).toReal := by
    unfold unitDyadicAbsSup P N
    simp_rw [he,iSup_sup_eq]
  rw [hSup]
  have hRead : max (unitDyadicExtremePair g).1 (unitDyadicExtremePair g).2 = max P.toReal N.toReal := by
    unfold unitDyadicExtremePair unitDyadicUpperMaximum unitDyadicAbsSup P N
    have hAbs (x : ℝ) : |max 0 x| = max 0 x := abs_of_nonneg (le_max_left _ _)
    simp only [hAbs]
  rw [hRead]
  rcases le_total P N with h | h
  · rw [sup_eq_right.mpr h,max_eq_right (ENNReal.toReal_mono hN h)]
  · rw [sup_eq_left.mpr h,max_eq_left (ENNReal.toReal_mono hP h)]

theorem unitIntervalExtremePair_max_eq_norm (f : C(unitInterval, ℝ)) :
    max (unitIntervalExtremePair f).1 (unitIntervalExtremePair f).2 = ‖f‖ := by
  change max (unitIntervalSupremum f) (unitIntervalSupremum (-f)) = ‖f‖
  apply le_antisymm
  · apply max_le
    · exact unitIntervalSupremum_le f fun t ↦
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t)
    · exact unitIntervalSupremum_le (-f) fun t ↦
        (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t)
  · let c := max (unitIntervalSupremum f) (unitIntervalSupremum (-f))
    have hBound (t : unitInterval) : |f t| ≤ c := by
      rw [abs_le]
      exact ⟨neg_le.mp ((le_unitIntervalSupremum (-f) t).trans (le_max_right _ _)),
        (le_unitIntervalSupremum f t).trans (le_max_left _ _)⟩
    exact (f.norm_le ((abs_nonneg (f 0)).trans (hBound 0))).mpr
      fun t ↦ by rw [Real.norm_eq_abs]; exact hBound t

namespace PlanarPoissonSample

theorem poissonCountNormalizedRawSwitchBridgeMaximum_eq_max_extremePair (n : ℕ) (p : State) :
    poissonCountNormalizedRawSwitchBridgeMaximum n p =
      max (poissonCountNormalizedRawSwitchBridgeExtremePair n p).1
        (poissonCountNormalizedRawSwitchBridgeExtremePair n p).2 := by
  let c := (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹
  let F := poissonRawSwitchBridgeProfile n p
  have hc : 0 ≤ c := by unfold c; positivity
  let G := poissonCountNormalizedRawSwitchBridgeProfile n p
  have hB : ∃ M : ℝ, ∀ t, |G t| ≤ M := by
    refine ⟨Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p),fun t ↦ ?_⟩
    rw [show G t = _ from (poissonSwitchEmpiricalCDF_discrepancy_eq n p t).symm,
      abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (abs_le.mpr ⟨by linarith [(poissonSwitchEmpiricalCDF n p t).2.1,t.2.2],
        by linarith [(poissonSwitchEmpiricalCDF n p t).2.2,t.2.1]⟩)
  have hM : unitDyadicAbsSup G = poissonCountNormalizedRawSwitchBridgeMaximum n p :=
    unitDyadicAbsSup_mul_of_nonneg hc F
  have hE : unitDyadicExtremePair G = poissonCountNormalizedRawSwitchBridgeExtremePair n p :=
    unitDyadicExtremePair_mul_of_nonneg hc F
  rw [← hM,← hE,unitDyadicAbsSup_eq_max_extremePair hB]

end PlanarPoissonSample

theorem bandJointCountNormalizedRawSwitchBridgeMaximum_eq_max_extremePair {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool) :
    bandJointCountNormalizedRawSwitchBridgeMaximum s z r A v =
      max (bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v).1
        (bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v).2 := by
  let c := (Real.sqrt (bandSwitchCountRealRate s z r A v))⁻¹
  let F := bandJointRawSwitchBridgeProfile s z r A v
  have hc : 0 ≤ c := by unfold c; positivity
  let G := bandJointCountNormalizedRawSwitchBridgeProfile s z r A v
  have hB : ∃ M : ℝ, ∀ t, |G t| ≤ M := by
    refine ⟨Real.sqrt (bandSegmentSwitchCountAtNat s z r A v),fun t ↦ ?_⟩
    rw [show G t = _ from (bandSwitchEmpiricalCDF_discrepancy_eq s z r A v t).symm,
      abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (abs_le.mpr ⟨by linarith [(bandSwitchEmpiricalCDF s z r A v t).2.1,t.2.2],
        by linarith [(bandSwitchEmpiricalCDF s z r A v t).2.2,t.2.1]⟩)
  have hM : unitDyadicAbsSup G = bandJointCountNormalizedRawSwitchBridgeMaximum s z r A v :=
    unitDyadicAbsSup_mul_of_nonneg hc F
  have hE : unitDyadicExtremePair G = bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v :=
    unitDyadicExtremePair_mul_of_nonneg hc F
  rw [← hM,← hE,unitDyadicAbsSup_eq_max_extremePair hB]

end NHBandPoisson
