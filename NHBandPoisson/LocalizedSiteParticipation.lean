module

public import NHBandPoisson.TheoremOneTwo
public import NHBandPoisson.TheoremThreeEight
public import Mathlib.Algebra.Order.Chebyshev

/-! A small localization core forces a lower bound on the inverse
participation ratio of the marked eigenline. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

def markedSiteIPR (P : BandMatrix W L) : ℝ :=
  ∑ i : Site W L, (P i i).re ^ 2

theorem markedSiteIPR_lineProjector (v : BandVector W L) :
    markedSiteIPR (lineProjector v) = ∑ i : Site W L, ‖v i‖ ^ 4 := by
  unfold markedSiteIPR
  apply Finset.sum_congr rfl
  intro i _
  rw [lineProjector_apply_diag]
  ring

theorem continuous_markedSiteIPR : Continuous (markedSiteIPR (W := W) (L := L)) :=
  continuous_finsetSum _ fun i _ ↦ (Complex.continuous_re.comp (continuous_id.matrix_elem i i)).pow 2

theorem markedSiteMass_sq_le_card_mul_markedSiteIPR (P : BandMatrix W L) (S : Finset (Site W L)) :
    markedSiteMass P S ^ 2 ≤ (S.card : ℝ) * markedSiteIPR P := by
  calc
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, (P i i).re ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ ↦ sq_nonneg (P i i).re)) (Nat.cast_nonneg _)

def localizedSiteIPRThreshold (W : ℕ) (C ε : ℝ) : ℝ :=
  (1 - ε) ^ 2 / (C * W * ((W : ℝ) + 1) / ε ^ 4)

def localizedSiteIPRMarks (W L : ℕ) (C ε : ℝ) : Set (BandMatrix W L) :=
  {P | localizedSiteIPRThreshold W C ε ≤ markedSiteIPR P}

theorem measurableSet_localizedSiteIPRMarks (W L : ℕ) (C ε : ℝ) :
    MeasurableSet (localizedSiteIPRMarks W L C ε) :=
  measurableSet_le measurable_const continuous_markedSiteIPR.measurable

theorem mem_localizedSiteIPRMarks_of_mass {P : BandMatrix W L} {S : Finset (Site W L)}
    {C ε : ℝ} (hW : 0 < W) (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hCard : (S.card : ℝ) ≤ C * W * ((W : ℝ) + 1) / ε ^ 4)
    (hMass : 1 - ε ≤ markedSiteMass P S) :
    P ∈ localizedSiteIPRMarks W L C ε := by
  have hPos : 0 < C * W * ((W : ℝ) + 1) / ε ^ 4 := by positivity
  have hIPR : 0 ≤ markedSiteIPR P := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  apply (div_le_iff₀ hPos).mpr
  calc
    (1 - ε) ^ 2 ≤ markedSiteMass P S ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hε') hMass _
    _ ≤ (S.card : ℝ) * markedSiteIPR P := markedSiteMass_sq_le_card_mul_markedSiteIPR P S
    _ ≤ markedSiteIPR P * (C * W * ((W : ℝ) + 1) / ε ^ 4) :=
      (mul_le_mul_of_nonneg_right hCard hIPR).trans_eq (mul_comm _ _)

theorem localizedLineMarks_subset_localizedSiteIPRMarks [NeZero (L * W)] {C ε : ℝ}
    (hW : 0 < W) (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1) :
    localizedLineMarks W L C ε ⊆ localizedSiteIPRMarks W L C ε := by
  rintro P ⟨a, k, hK, hMass⟩
  exact mem_localizedSiteIPRMarks_of_mass hW hC hε hε' hK hMass

theorem openLocalizedLineMarks_subset_localizedSiteIPRMarks {C ε : ℝ}
    (hW : 0 < W) (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1) :
    openLocalizedLineMarks W L C ε ⊆ localizedSiteIPRMarks W L C ε := by
  rintro P ⟨a, k, hK, hMass⟩
  exact mem_localizedSiteIPRMarks_of_mass hW hC hε hε' hK hMass

theorem theorem1_2_siteParticipation :
    ∃ C > 0, ∀ (m n : ℕ), 4 ≤ n + 1 →
    ∀ {δ ε : ℝ}, 0 < δ → δ < 1 → 0 < ε → ε < 1 / 2 → ∀ z ∈ bulk δ,
      ENNReal.ofReal (1 - ε) ≤ rightPointwiseEigenlineKernel m n z
        (localizedSiteIPRMarks (m + 1) (n + 1) C ε) ∧
      ENNReal.ofReal (1 - ε) ≤ leftPointwiseEigenlineKernel m n z
        (localizedSiteIPRMarks (m + 1) (n + 1) C ε) := by
  obtain ⟨C, hC, hLoc⟩ := theorem1_2
  refine ⟨C, hC, ?_⟩
  intro m n hn δ ε hδ hδ' hε hε' z hz
  have hInc : localizedLineMarks (m + 1) (n + 1) C ε ⊆ localizedSiteIPRMarks (m + 1) (n + 1) C ε :=
    localizedLineMarks_subset_localizedSiteIPRMarks (Nat.succ_pos _) hC hε (by linarith)
  obtain ⟨hR, hL⟩ := hLoc m n hn hδ hδ' hε hε' z hz
  exact ⟨hR.trans (measure_mono hInc), hL.trans (measure_mono hInc)⟩

theorem theorem3_8_siteParticipation {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ (m n : ℕ), ∀ z ∈ bulk δ, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ENNReal.ofReal (1 - ε) ≤ openRightPointwiseEigenlineKernel m n z
        (localizedSiteIPRMarks (m + 1) (n + 1) C ε) ∧
      ENNReal.ofReal (1 - ε) ≤ openLeftPointwiseEigenlineKernel m n z
        (localizedSiteIPRMarks (m + 1) (n + 1) C ε) := by
  obtain ⟨C, hC, hLoc⟩ := (theorem3_8 hδ hδ').massLocalization
  refine ⟨C, hC, ?_⟩
  intro m n z hz ε hε hε'
  have hInc : openLocalizedLineMarks (m + 1) (n + 1) C ε ⊆ localizedSiteIPRMarks (m + 1) (n + 1) C ε :=
    openLocalizedLineMarks_subset_localizedSiteIPRMarks (Nat.succ_pos _) hC hε (by linarith)
  obtain ⟨hR, hL⟩ := hLoc m n z hz hε hε'
  exact ⟨hR.trans (measure_mono hInc), hL.trans (measure_mono hInc)⟩

end NHBandPoisson
