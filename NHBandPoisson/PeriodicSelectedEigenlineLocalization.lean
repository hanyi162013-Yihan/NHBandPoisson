module

public import NHBandPoisson.PeriodicCenteredEigenlineLocalization
public import NHBandPoisson.PeriodicRadialRankAnchor

/-! Quantitative localization at a sampled maximizer holds for
any measurable selection of the spectral index, including radial rank. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

theorem measurableSet_selectedCenteredEigenlineLocalized (δ : ℝ) (r : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (left : Bool) {select : BandMatrix W L → Fin (Fintype.card (Site W L))} (hSelect : Measurable select) :
    MeasurableSet {A | CenteredEigenlineLocalized δ r t left (select A) A} := by
  have he : {A | CenteredEigenlineLocalized δ r t left (select A) A} =
      ⋃ j, (select ⁻¹' {j}) ∩ {A | CenteredEigenlineLocalized δ r t left j A} := by
    ext A
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨select A, rfl, h⟩
    · intro h
      obtain ⟨j, hj, hA⟩ := mem_iUnion.mp h
      have he : select A = j := hj
      simpa only [mem_ofPred_eq, he] using hA
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hSelect (measurableSet_singleton j)).inter
    (measurableSet_centeredEigenlineLocalized δ r ht left j)

omit [NeZero L] in
theorem centeredSelectedEigenlineLaw_localized (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (p K : ℝ) (hp : 0 < p) (hK : 0 < K) :
    ∃ C > 0, ∃ a > 0, ∃ N₀ : ℕ,
      ∀ W L : ℕ, 0 < W → ∀ hL : 4 ≤ L, N₀ ≤ W * L →
        let : NeZero L := ⟨by omega⟩
        ∀ (left : Bool) (select : BandMatrix W L → Fin (Fintype.card (Site W L))), Measurable select →
          centeredSelectedEigenlineLaw left select {A |
            ¬ CenteredEigenlineLocalized δ (poissonCollarBlocks a W (W * L))
              (((W * L : ℕ) : ℝ)^(-K)) left (select A) A} ≤ ENNReal.ofReal (C * ((W * L : ℕ) : ℝ)^(-p)) := by
  obtain ⟨C, hC, a, ha, N₀, hFixed⟩ :=
    centeredEigenlineLaw_localized δ hδ hδ' (p + 1) K (by positivity) hK
  refine ⟨C, hC, a, ha, N₀, ?_⟩
  intro W L hW hL hN
  let : NeZero L := ⟨by omega⟩
  dsimp only
  intro left select hSelect
  let N := W * L
  let r := poissonCollarBlocks a W N
  let t := (N : ℝ)^(-K)
  let Bad := {A | ¬ CenteredEigenlineLocalized δ r t left (select A) A}
  have hBad : MeasurableSet Bad :=
    (measurableSet_selectedCenteredEigenlineLocalized δ r (show 0 ≤ t by positivity) left hSelect).compl
  have hBound (j : Fin (Fintype.card (Site W L))) :
      ((centeredEigenlineLaw left j).restrict (select ⁻¹' {j})) Bad ≤ ENNReal.ofReal (C * (N : ℝ)^(-(p + 1))) := by
    rw [Measure.restrict_apply hBad]
    refine (measure_mono (t := {A | ¬ CenteredEigenlineLocalized δ r t left j A}) ?_).trans
      (hFixed W L hW hL hN left j)
    intro A hA
    have he : select A = j := hA.2
    simpa only [Bad, mem_ofPred_eq, he] using hA.1
  change centeredSelectedEigenlineLaw left select Bad ≤ _
  rw [centeredSelectedEigenlineLaw, Measure.sum_apply _ hBad, tsum_fintype]
  calc
    _ ≤ ∑ _j : Fin (Fintype.card (Site W L)), ENNReal.ofReal (C * (N : ℝ)^(-(p + 1))) :=
      Finset.sum_le_sum fun j _ ↦ hBound j
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (C * (N : ℝ)^(-(p + 1))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_site, nsmul_eq_mul]
    _ = _ := by
      have hN₀ : (0 : ℝ) < N := by exact_mod_cast Nat.mul_pos hW (show 0 < L by omega)
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hN₀.le]
      congr 1
      rw [mul_left_comm (N : ℝ) C, show (N : ℝ) * (N : ℝ)^(-(p + 1)) = (N : ℝ)^(-p) by
        calc
          _ = (N : ℝ)^(1 : ℝ) * (N : ℝ)^(-(p + 1)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hN₀]; ring_nf]

end NHBandPoisson
