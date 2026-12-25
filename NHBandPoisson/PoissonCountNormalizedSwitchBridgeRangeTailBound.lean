module

public import NHBandPoisson.PoissonRawSwitchBridgeRangeMoments
public import NHBandPoisson.CountNormalizedSwitchBridgeRangeLimit
public import NHBandPoisson.PoissonSwitchCountLowRateTail

/-! Normalizing by the observed count retains a uniform inverse-fourth
tail. A small rate is rare, and the discrepancy is bounded by the
square root of the observed count on that event. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonCountNormalizedRawSwitchBridgeRange_eq_scale (n : ℕ) (p : State) :
    poissonCountNormalizedRawSwitchBridgeRange n p =
      (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹*poissonRawSwitchBridgeRange n p := by
  let c := (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹
  let V := poissonRawSwitchBridgeExtremePair n p
  change c*V.1+c*V.2 = c*(V.1+V.2)
  rw [mul_add]

theorem poissonCountNormalizedRawSwitchBridgeRange_nonneg (n : ℕ) (p : State) :
    0 ≤ poissonCountNormalizedRawSwitchBridgeRange n p := by
  rw [poissonCountNormalizedRawSwitchBridgeRange_eq_scale]
  exact mul_nonneg (by positivity) (poissonRawSwitchBridgeRange_nonneg n p)

theorem poissonCountNormalizedRawSwitchBridgeRange_le_count (n : ℕ) (p : State) :
    poissonCountNormalizedRawSwitchBridgeRange n p ≤ 2*Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p) := by
  let N := poissonLineSwitchCountReal (n:ℝ) p
  have hN₀ : 0 ≤ N := ENNReal.toReal_nonneg
  by_cases hn : 0 < n
  · by_cases hN : 0 < N
    · have h (t : unitInterval) : |poissonCountNormalizedRawSwitchBridgeProfile n p t| ≤ Real.sqrt N := by
        let Y := poissonLineSwitchCountReal ((t:ℝ)*(n:ℝ)) p
        have hY₀ : 0 ≤ Y := ENNReal.toReal_nonneg
        have hY : Y ≤ N := monotone_poissonLineSwitchCount_toReal p
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg n))
        rw [poissonCountNormalizedRawSwitchBridgeProfile_eq p t hn hN]
        change |Real.sqrt N*(Y/N-(t:ℝ))| ≤ Real.sqrt N
        rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
        exact abs_le.mpr ⟨by linarith [div_nonneg hY₀ hN.le,t.2.2],
          by linarith [(div_le_one₀ hN).mpr hY,t.2.1]⟩
      rw [poissonCountNormalizedRawSwitchBridgeRange,poissonCountNormalizedRawSwitchBridgeExtremePair_eq_csSup]
      have hU : sSup (range fun t ↦ poissonCountNormalizedRawSwitchBridgeProfile n p t) ≤ Real.sqrt N :=
        csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (h t))
      have hD : sSup (range fun t ↦ -poissonCountNormalizedRawSwitchBridgeProfile n p t) ≤ Real.sqrt N :=
        csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact (neg_le_abs _).trans (h t))
      change _ + _ ≤ 2*Real.sqrt N
      linarith
    · have hZ : N = 0 := le_antisymm (le_of_not_gt hN) hN₀
      rw [poissonCountNormalizedRawSwitchBridgeRange_eq_scale,poissonSwitchCountRealRate]
      change (Real.sqrt (N/(n:ℝ)))⁻¹*poissonRawSwitchBridgeRange n p ≤ 2*Real.sqrt N
      simp [hZ]
  · have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    rw [poissonCountNormalizedRawSwitchBridgeRange_eq_scale,poissonSwitchCountRealRate]
    simp

set_option maxHeartbeats 7000000 in
theorem exists_measureReal_poissonCountNormalizedRawSwitchBridgeRange_gt_le :
    ∃ K ≥ (0:ℝ), ∀ (n : ℕ) (x : ℝ), 0 < x →
      law.real {p | x < poissonCountNormalizedRawSwitchBridgeRange n p} ≤ K/x^4 := by
  obtain ⟨A,hA,hRaw⟩ := exists_measureReal_poissonRawSwitchBridgeRange_gt_le
  obtain ⟨C,hC,hLow⟩ := exists_measureReal_poissonSwitchCountRealRate_lt_half_le
  let a := (4/Real.pi)/2
  let s := Real.sqrt a
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 < s := Real.sqrt_pos_of_pos ha
  refine ⟨A/s^4+C*(4*a)^2,by positivity,fun n x hx ↦ ?_⟩
  by_cases hn : 0 < n
  · let E : Set State := {p | x*s < poissonRawSwitchBridgeRange n p}
    let F : Set State := {p | poissonSwitchCountRealRate n p < a} ∩ {p | x^2 ≤ 4*a*(n:ℝ)}
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    have hSub : {p | x < poissonCountNormalizedRawSwitchBridgeRange n p} ⊆ E ∪ F := by
      intro p hp
      change x < poissonCountNormalizedRawSwitchBridgeRange n p at hp
      by_cases hRate : poissonSwitchCountRealRate n p < a
      · right
        refine ⟨hRate,?_⟩
        have hN : poissonLineSwitchCountReal (n:ℝ) p ≤ a*(n:ℝ) :=
          (div_lt_iff₀ hn₀).mp hRate |>.le
        have hRange := hp.le.trans (poissonCountNormalizedRawSwitchBridgeRange_le_count n p)
        have hSq := pow_le_pow_left₀ hx.le hRange 2
        have hN₀ : 0 ≤ poissonLineSwitchCountReal (n:ℝ) p := ENNReal.toReal_nonneg
        rw [mul_pow,Real.sq_sqrt hN₀] at hSq
        change x^2 ≤ 4*a*(n:ℝ)
        nlinarith
      · left
        change x*s < poissonRawSwitchBridgeRange n p
        apply lt_of_not_ge
        intro hR
        have hS : (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹ ≤ s⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt (le_of_not_gt hRate))
        rw [poissonCountNormalizedRawSwitchBridgeRange_eq_scale] at hp
        have hBound := mul_le_mul hS hR (poissonRawSwitchBridgeRange_nonneg n p) (inv_nonneg.mpr hs.le)
        rw [show s⁻¹*(x*s) = x by field_simp [hs.ne']] at hBound
        exact hp.not_ge hBound
    have hF : law.real F ≤ C*(4*a)^2/x^4 := by
      by_cases hLarge : x^2 ≤ 4*a*(n:ℝ)
      · refine (measureReal_mono (inter_subset_left : F ⊆ {p | poissonSwitchCountRealRate n p < a})).trans
          ((hLow n hn).trans ?_)
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hh := pow_le_pow_left₀ (sq_nonneg x) hLarge 2
        have he : ((4*a*(n:ℝ))^2) = (4*a)^2*(n:ℝ)^2 := by ring
        rw [← pow_mul,he] at hh
        exact (mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring)
      · have hE : F = ∅ := by
          ext p
          simp [F,hLarge]
        rw [hE,measureReal_empty]
        positivity
    calc
      _ ≤ law.real (E ∪ F) := measureReal_mono hSub
      _ ≤ law.real E+law.real F := measureReal_union_le E F
      _ ≤ A/(x*s)^4+C*(4*a)^2/x^4 := add_le_add (hRaw n (x*s) (by positivity)) hF
      _ = _ := by rw [mul_pow]; ring
  · have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hZ (p : State) : poissonCountNormalizedRawSwitchBridgeRange 0 p = 0 := by
      rw [poissonCountNormalizedRawSwitchBridgeRange_eq_scale,poissonSwitchCountRealRate]
      simp
    simp_rw [hZ,show ¬ x < 0 from hx.not_gt,ofPred_false,measureReal_empty]
    positivity

end NHBandPoisson.PlanarPoissonSample
