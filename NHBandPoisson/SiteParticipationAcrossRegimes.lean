module

public import NHBandPoisson.BulkBlockMassParticipation
public import NHBandPoisson.LocalizedSiteParticipation
public import NHBandPoisson.PinnedEigenvectorMagnitude

/-! Site participation gives consequences of both the wide-band
sup-norm estimate and the narrow-band conditional localization law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W L : ℕ}

def normalizedSiteIPR (v : BandVector W L) : ℝ :=
  ((W * L : ℕ) : ℝ) * markedSiteIPR (lineProjector v)

theorem continuous_normalizedSiteIPR : Continuous (normalizedSiteIPR (W := W) (L := L)) := by
  unfold normalizedSiteIPR
  exact continuous_const.mul (continuous_markedSiteIPR.comp continuous_lineProjector)

theorem normalizedSiteIPR_bounds {v : BandVector W L} (hv : totalMass v = 1) :
    1 ≤ normalizedSiteIPR v ∧ normalizedSiteIPR v ≤ ((W * L : ℕ) : ℝ) * ‖v‖ ^ 2 := by
  have hMass : (∑ i : Site W L, ‖v i‖ ^ 2) = 1 := (totalMass_eq_sum_site v).symm.trans hv
  rw [normalizedSiteIPR, markedSiteIPR_lineProjector]
  constructor
  · have hCS : (∑ i : Site W L, ‖v i‖ ^ 2) ^ 2 ≤
        ((Finset.univ : Finset (Site W L)).card : ℝ) * ∑ i : Site W L, (‖v i‖ ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simpa only [hMass, one_pow, Finset.card_univ, card_site, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num] using hCS
  · have hTerm (i : Site W L) : ‖v i‖ ^ 4 ≤ ‖v‖ ^ 2 * ‖v i‖ ^ 2 := by
      rw [show ‖v i‖ ^ 4 = ‖v i‖ ^ 2 * ‖v i‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2) (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ i : Site W L, ‖v‖ ^ 2 * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hTerm i
      _ = _ := by rw [← Finset.mul_sum, hMass, mul_one]

theorem normalizedSiteIPR_le_rpow_of_norm_le {v : BandVector W L} {ε : ℝ}
    (hN : 0 < W * L) (hv : totalMass v = 1)
    (hn : ‖v‖ ≤ ((W * L : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε)) :
    normalizedSiteIPR v ≤ ((W * L : ℕ) : ℝ) ^ (2 * ε) := by
  let N : ℝ := ((W * L : ℕ) : ℝ)
  have hPos : 0 < N := by
    change 0 < ((W * L : ℕ) : ℝ)
    exact_mod_cast hN
  refine (normalizedSiteIPR_bounds hv).2.trans ?_
  change N * ‖v‖ ^ 2 ≤ N ^ (2 * ε)
  calc
    _ ≤ N * (N ^ (-(1 / 2 : ℝ) + ε)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hPos.le
    _ = N ^ (1 : ℝ) * N ^ ((-(1 / 2 : ℝ) + ε) * (2 : ℕ)) := by
      rw [Real.rpow_one, Real.rpow_mul_natCast hPos.le]
    _ = _ := by
      rw [← Real.rpow_add hPos]
      congr 1
      push_cast
      ring

theorem theorem1_1_siteParticipation (W L : ℕ → ℕ) (δ D : ℝ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hδ : 0 < δ) (hδ' : δ < 1) (hD : 0 < D)
    (hWide : Tendsto (fun n ↦ (W n : ℝ) / Real.sqrt ((W n * L n : ℕ) : ℝ)) atTop atTop) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, matrixLaw (W n) (L n)
        (bad δ normalizedSiteIPR (((W n * L n : ℕ) : ℝ) ^ (ε n))) ≤
          ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) := by
  obtain ⟨e, he, hT, hB⟩ := (theorem1_1_vanishingError W L δ D hW hL hN hδ hδ' hD).1 hWide
  refine ⟨fun n ↦ 2 * e n, fun n ↦ mul_pos (by norm_num) (he n), ?_, ?_⟩
  · simpa only [mul_zero] using hT.const_mul 2
  filter_upwards [hB] with n hn
  apply (measure_mono ?_).trans hn
  intro A hA
  rw [mem_bad_iff] at hA ⊢
  obtain ⟨z, hz, v, hv, hEig, hFail⟩ := hA
  refine ⟨z, hz, v, hv, hEig, lt_of_not_ge fun h ↦ ?_⟩
  have hSize : 0 < W n * L n := Nat.mul_pos (hW n) (by have := hL n; omega)
  exact (not_lt_of_ge (normalizedSiteIPR_le_rpow_of_norm_le hSize hv h)) hFail

def normalizedSiteIPRMarks (W L : ℕ) (T : ℝ) : Set (BandMatrix W L) :=
  {P | T ≤ ((W * L : ℕ) : ℝ) * markedSiteIPR P}

theorem measurableSet_normalizedSiteIPRMarks (W L : ℕ) (T : ℝ) :
    MeasurableSet (normalizedSiteIPRMarks W L T) :=
  measurableSet_le measurable_const (continuous_const.mul continuous_markedSiteIPR).measurable

theorem localizedSiteIPRMarks_subset_normalizedSiteIPRMarks {C ε T : ℝ} (hC : 0 < C)
    (hW : 0 < W) (hL : 0 < L) (hε : 0 < ε)
    (hSmall : T * (C * ((W : ℝ) + 1) / L) ≤ (1 - ε) ^ 2 * ε ^ 4) :
    localizedSiteIPRMarks W L C ε ⊆ normalizedSiteIPRMarks W L T := by
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hD : 0 < C * ((W : ℝ) + 1) / L := by positivity
  have hEq : ((W * L : ℕ) : ℝ) * localizedSiteIPRThreshold W C ε =
      ((1 - ε) ^ 2 * ε ^ 4) / (C * ((W : ℝ) + 1) / L) := by
    rw [Nat.cast_mul, localizedSiteIPRThreshold]
    field_simp
  intro P hP
  change T ≤ ((W * L : ℕ) : ℝ) * markedSiteIPR P
  exact ((le_div_iff₀ hD).mpr hSmall).trans
    (hEq ▸ mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (W * L)))

theorem theorem1_2_normalizedSiteParticipation
    (m n : ℕ → ℕ) (hn : ∀ k, 4 ≤ n k + 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (z : ℕ → ℂ) (hz : ∀ k, z k ∈ bulk δ)
    (hNarrow : Tendsto (fun k ↦ (((m k + 1 : ℕ) : ℝ) + 1) / ((n k + 1 : ℕ) : ℝ)) atTop (𝓝 0))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∀ᶠ k in atTop, ENNReal.ofReal (1 - ε) ≤ rightPointwiseEigenlineKernel (m k) (n k) (z k)
      (normalizedSiteIPRMarks (m k + 1) (n k + 1) T) ∧
      ENNReal.ofReal (1 - ε) ≤ leftPointwiseEigenlineKernel (m k) (n k) (z k)
        (normalizedSiteIPRMarks (m k + 1) (n k + 1) T) := by
  obtain ⟨C, hC, hLoc⟩ := theorem1_2_siteParticipation
  have hT : Tendsto (fun k ↦ T * (C * (((m k + 1 : ℕ) : ℝ) + 1) / ((n k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_zero] using (hNarrow.const_mul C).const_mul T
  have hPos : 0 < (1 - ε) ^ 2 * ε ^ 4 := by
    have : 0 < 1 - ε := by linarith
    positivity
  filter_upwards [hT.eventually_le_const hPos] with k hk
  have hInc := localizedSiteIPRMarks_subset_normalizedSiteIPRMarks hC
    (Nat.succ_pos (m k)) (Nat.succ_pos (n k)) hε hk
  obtain ⟨hR, hL⟩ := hLoc (m k) (n k) (hn k) hδ hδ' hε hε' (z k) (hz k)
  exact ⟨hR.trans (measure_mono hInc), hL.trans (measure_mono hInc)⟩


theorem tendsto_succ_add_one_bandwidthRatio {m n : ℕ → ℕ}
    (h : Tendsto (fun k ↦ ((m k + 1 : ℕ) : ℝ) / ((n k + 1 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (((m k + 1 : ℕ) : ℝ) + 1) / ((n k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _
    (by simpa only [mul_zero] using h.const_mul (2 : ℝ))
  apply Eventually.of_forall
  intro k
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hW : 1 ≤ ((m k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m k)
  linarith

private theorem tendsto_one_of_eventually_one_sub_le {p : ℕ → ℝ≥0∞} (hOne : ∀ k, p k ≤ 1)
    (hLower : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ᶠ k in atTop, ENNReal.ofReal (1 - ε) ≤ p k) :
    Tendsto p atTop (𝓝 1) := by
  apply tendsto_order.mpr
  refine ⟨?_, fun a ha ↦ Eventually.of_forall fun k ↦ (hOne k).trans_lt ha⟩
  intro a ha
  have hA := (ENNReal.toReal_lt_toReal ha.ne_top ENNReal.one_ne_top).mpr ha
  rw [ENNReal.toReal_one] at hA
  let ε := min (1 / 4) ((1 - a.toReal) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε' : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hLT : a < ENNReal.ofReal (1 - ε) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt ha.ne_top).mpr
    have hMin : ε ≤ (1 - a.toReal) / 2 := min_le_right _ _
    linarith
  exact (hLower ε hε hε').mono fun _ hk ↦ hLT.trans_le hk

theorem theorem1_2_normalizedSiteParticipation_tendsto
    (m n : ℕ → ℕ) (hn : ∀ k, 4 ≤ n k + 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (z : ℕ → ℂ) (hz : ∀ k, z k ∈ bulk δ)
    (hNarrow : Tendsto (fun k ↦ ((m k + 1 : ℕ) : ℝ) / ((n k + 1 : ℕ) : ℝ)) atTop (𝓝 0)) (T : ℝ) :
    Tendsto (fun k ↦ rightPointwiseEigenlineKernel (m k) (n k) (z k)
      (normalizedSiteIPRMarks (m k + 1) (n k + 1) T)) atTop (𝓝 1) ∧
    Tendsto (fun k ↦ leftPointwiseEigenlineKernel (m k) (n k) (z k)
      (normalizedSiteIPRMarks (m k + 1) (n k + 1) T)) atTop (𝓝 1) := by
  have h (ε : ℝ) (he : 0 < ε) (he' : ε < 1 / 2) :=
    theorem1_2_normalizedSiteParticipation m n hn hδ hδ' z hz
      (tendsto_succ_add_one_bandwidthRatio hNarrow) T he he'
  refine ⟨tendsto_one_of_eventually_one_sub_le ?_ (fun ε he he' ↦ (h ε he he').mono fun _ hp ↦ hp.1),
    tendsto_one_of_eventually_one_sub_le ?_ (fun ε he he' ↦ (h ε he he').mono fun _ hp ↦ hp.2)⟩
  · intro k
    letI := isMarkovKernel_rightPointwiseEigenlineKernel (m k) (n k) (hn k)
    exact prob_le_one
  · intro k
    letI := isMarkovKernel_leftPointwiseEigenlineKernel (m k) (n k) (hn k)
    exact prob_le_one

end NHBandPoisson
