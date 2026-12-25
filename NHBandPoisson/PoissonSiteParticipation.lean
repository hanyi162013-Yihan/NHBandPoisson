module

public import NHBandPoisson.LocalizedPoissonWindowCounts
public import NHBandPoisson.LocalizedPoissonPointProcessLimit
public import NHBandPoisson.SiteParticipationAcrossRegimes

/-! Filtering the microscopic spectrum by a site participation
threshold preserves the Poisson limit while the normalized threshold diverges. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def poissonSiteParticipationMarks (W L : ℕ) (ε : ℝ) : Set (BandMatrix W L) :=
  localizedSiteIPRMarks W L 800000009 ε

theorem measurableSet_poissonSiteParticipationMarks (W L : ℕ) (ε : ℝ) :
    MeasurableSet (poissonSiteParticipationMarks W L ε) :=
  measurableSet_localizedSiteIPRMarks W L _ ε

theorem eigenlineWindowFailures_antitone_marks {W L : ℕ} {U : Set ℂ} {S T : Set (BandMatrix W L)}
    (h : S ⊆ T) : eigenlineWindowFailures U T ⊆ eigenlineWindowFailures U S := by
  rintro A (⟨j, hj⟩ | ⟨j, hj⟩)
  · exact Or.inl ⟨j, hj.1, fun hS ↦ hj.2 (h hS)⟩
  · exact Or.inr ⟨j, hj.1, fun hS ↦ hj.2 (h hS)⟩

theorem bulkWindowEigenlineLocalization_of_marks_subset
    {μ : ∀ W L, Measure (BandMatrix W L)} [∀ W L, IsFiniteMeasure (μ W L)]
    {S T : ∀ W L, ℝ → Set (BandMatrix W L)}
    (hS : BulkWindowEigenlineLocalization μ S)
    (hInc : ∀ W L, 1 ≤ W → 4 ≤ L → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → S W L ε ⊆ T W L ε) :
    BulkWindowEigenlineLocalization μ T := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨C, hC, b, hb, hTail⟩ := hS δ hδ hδ' W L hW hL hN hScale
  refine ⟨C, hC, b, hb, ?_⟩
  filter_upwards [hTail] with n hBound
  intro R hR hSmall z hz B hBR hB ε hε hε' s
  exact (measureReal_mono (eigenlineWindowFailures_antitone_marks (hInc _ _ (hW n) (hL n) ε hε hε'))
    (measure_ne_top _ _)).trans (hBound R hR hSmall z hz B hBR hB ε hε hε')

theorem bulkWindowSiteParticipation_ring
    (h : BulkWindowEigenlineLocalization matrixLaw periodicMassLocalizedMarks) :
    BulkWindowEigenlineLocalization matrixLaw poissonSiteParticipationMarks := by
  apply bulkWindowEigenlineLocalization_of_marks_subset h
  intro W L hW hL ε hε hε'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show W ≠ 0 by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  rw [periodicMassLocalizedMarks_succ]
  exact localizedLineMarks_subset_localizedSiteIPRMarks (Nat.succ_pos _) (by norm_num) hε (by linarith)

theorem bulkWindowSiteParticipation_open
    (h : BulkWindowEigenlineLocalization openMatrixLaw openMassLocalizedMarks) :
    BulkWindowEigenlineLocalization openMatrixLaw poissonSiteParticipationMarks := by
  apply bulkWindowEigenlineLocalization_of_marks_subset h
  intro W L hW _ ε hε hε'
  exact openLocalizedLineMarks_subset_localizedSiteIPRMarks hW (by norm_num) hε (by linarith)

def poissonNormalizedSiteIPRThreshold (W L : ℕ) : ℝ :=
  ((W * L : ℕ) : ℝ) * localizedSiteIPRThreshold W 800000009 (poissonLocalizationTolerance W (W * L))

theorem poissonSiteParticipationMarks_eq_normalized {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    poissonSiteParticipationMarks W L (poissonLocalizationTolerance W (W * L)) =
      normalizedSiteIPRMarks W L (poissonNormalizedSiteIPRThreshold W L) := by
  have hN : 0 < ((W * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hW hL
  ext P
  exact (mul_le_mul_iff_right₀ hN).symm

theorem tendsto_poissonNormalizedSiteIPRThreshold (W L : ℕ → ℕ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ poissonNormalizedSiteIPRThreshold (W n) (L n)) atTop atTop := by
  let e n := poissonLocalizationTolerance (W n) (W n * L n)
  let f n := 800000009 * (W n : ℝ) * ((W n : ℝ) + 1) / e n ^ 4 / ((W n * L n : ℕ) : ℝ)
  have hf : Tendsto f atTop (𝓝 0) :=
    tendsto_poissonLocalizationIntervalFraction W L hW hL hN hScale (by norm_num)
  have hfPos (n : ℕ) : 0 < f n := by
    have hLn : 0 < L n := by have := hL n; omega
    have hNn : 1 < W n * L n :=
      (by decide : 1 < 4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n)))
    have hE : 0 < e n := (poissonLocalizationTolerance_pos_lt_half (hW n) hNn).1
    have hWn : 0 < (W n : ℝ) := by exact_mod_cast hW n
    have hNn' : 0 < ((W n * L n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (hW n) hLn
    dsimp only [f]
    positivity
  have hf' : Tendsto f atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hf, Eventually.of_forall hfPos⟩
  have hNum : Tendsto (fun n ↦ (1 - e n) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_poissonLocalizationTolerance W (fun n ↦ W n * L n) hScale)).pow 2
  apply (hNum.pos_mul_atTop zero_lt_one hf'.inv_tendsto_nhdsGT_zero).congr'
  apply Eventually.of_forall
  intro n
  change (1 - e n) ^ 2 * (f n)⁻¹ = _
  change (1 - e n) ^ 2 * (800000009 * (W n : ℝ) * ((W n : ℝ) + 1) / e n ^ 4 /
    ((W n * L n : ℕ) : ℝ))⁻¹ = ((W n * L n : ℕ) : ℝ) *
      ((1 - e n) ^ 2 / (800000009 * (W n : ℝ) * ((W n : ℝ) + 1) / e n ^ 4))
  rw [inv_div]
  simp only [div_eq_mul_inv]
  ring


theorem eventually_poissonWindowNormalizedIPRFailures_le
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} (h : BulkWindowEigenlineLocalization μ poissonSiteParticipationMarks)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRad : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (R n + 1)) atTop (𝓝 0)) :
    ∃ D ≥ 0, ∀ᶠ n in atTop, ∀ z ∈ bulk δ, ∀ B ⊆ closedBall (0 : ℂ) (R n), MeasurableSet B →
      let s := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) z)
      (μ (W n) (L n)).real (eigenlineWindowFailures ((fun w : ℂ ↦ (s : ℂ) * (w - z)) ⁻¹' B)
        (normalizedSiteIPRMarks (W n) (L n) (poissonNormalizedSiteIPRThreshold (W n) (L n)))) ≤
        D * poissonObservationErrorScale (W n) (W n * L n) (R n + 1) := by
  obtain ⟨D, hD, hTail⟩ := eventually_poissonWindowEigenlineFailures_le_of_growing
    h hδ hδ' W L hW hL hN hScale R hR hRad
  refine ⟨D, hD, ?_⟩
  filter_upwards [hTail] with n hn
  intro z hz B hB hBm s
  have hL' : 0 < L n := by have := hL n; omega
  rw [← poissonSiteParticipationMarks_eq_normalized (hW n) hL']
  exact hn z hz B hB hBm

end NHBandPoisson
