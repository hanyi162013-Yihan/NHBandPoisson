module

public import NHBandPoisson.TheoremOneOneVanishingError

/-! Simultaneous block equidistribution controls the normalized
inverse participation ratio and total variation from uniform mass. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W L : ℕ}

def normalizedBlockIPR (v : BandVector W L) : ℝ :=
  (L : ℝ) * ∑ b : Fin L, blockMass v b ^ 2

def blockMassVariation (v : BandVector W L) : ℝ :=
  (∑ b : Fin L, |blockMass v b - (L : ℝ)⁻¹|) / 2

theorem continuous_normalizedBlockIPR : Continuous (normalizedBlockIPR (W := W) (L := L)) :=
  continuous_const.mul (continuous_finsetSum _ fun b _ ↦ (continuous_blockMass b).pow 2)

theorem continuous_blockMassVariation : Continuous (blockMassVariation (W := W) (L := L)) :=
  (continuous_finsetSum _ fun b _ ↦ ((continuous_blockMass b).sub continuous_const).abs).div_const 2

theorem normalizedBlockIPR_sub_one_eq {v : BandVector W L} (hL : 0 < L) (hv : totalMass v = 1) :
    normalizedBlockIPR v - 1 =
      (∑ b : Fin L, ((L : ℝ) * blockMass v b - 1) ^ 2) / L := by
  have hℓ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hTerm (b : Fin L) : ((L : ℝ) * blockMass v b - 1) ^ 2 =
      (L : ℝ) ^ 2 * blockMass v b ^ 2 - 2 * L * blockMass v b + 1 := by ring
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show (∑ b : Fin L, blockMass v b) = 1 from hv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [eq_div_iff hℓ.ne']
  unfold normalizedBlockIPR
  ring

theorem normalizedBlockIPR_bounds {v : BandVector W L} (hL : 0 < L) (hv : totalMass v = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hFlat : relativeBlockError v ≤ ε) :
    1 ≤ normalizedBlockIPR v ∧ normalizedBlockIPR v ≤ 1 + ε ^ 2 := by
  have hℓ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hE := (relativeBlockError_le_iff hε).mp hFlat
  have hTerm (b : Fin L) : ((L : ℝ) * blockMass v b - 1) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs ((L : ℝ) * blockMass v b - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hE b) _
  have hSum : (∑ b : Fin L, ((L : ℝ) * blockMass v b - 1) ^ 2) ≤ (L : ℝ) * ε ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) ↦ hTerm b)
  have h₀ : 0 ≤ (∑ b : Fin L, ((L : ℝ) * blockMass v b - 1) ^ 2) / (L : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun b _ ↦ sq_nonneg ((L : ℝ) * blockMass v b - 1))) hℓ.le
  have h₁ : (∑ b : Fin L, ((L : ℝ) * blockMass v b - 1) ^ 2) / (L : ℝ) ≤ ε ^ 2 :=
    (div_le_iff₀ hℓ).mpr (by rwa [mul_comm (ε ^ 2)])
  rw [← normalizedBlockIPR_sub_one_eq hL hv] at h₀ h₁
  exact ⟨by linarith, by linarith⟩

theorem blockMassVariation_le_of_relativeBlockError {v : BandVector W L} (hL : 0 < L)
    {ε : ℝ} (hε : 0 ≤ ε) (hFlat : relativeBlockError v ≤ ε) : blockMassVariation v ≤ ε / 2 := by
  have hℓ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hE := (relativeBlockError_le_iff hε).mp hFlat
  have hTerm (b : Fin L) : |blockMass v b - (L : ℝ)⁻¹| ≤ ε / L := by
    rw [show blockMass v b - (L : ℝ)⁻¹ = ((L : ℝ) * blockMass v b - 1) / L by
      field_simp, abs_div, abs_of_pos hℓ]
    exact div_le_div_of_nonneg_right (hE b) hℓ.le
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    (∑ b : Fin L, |blockMass v b - (L : ℝ)⁻¹|) ≤ ∑ _ : Fin L, ε / L :=
      Finset.sum_le_sum fun b _ ↦ hTerm b
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem sum_blockMass_deviation_eq_zero {v : BandVector W L} (hL : 0 < L) (hv : totalMass v = 1) :
    ∑ b : Fin L, (blockMass v b - (L : ℝ)⁻¹) = 0 := by
  have hℓ : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [Finset.sum_sub_distrib, show (∑ b : Fin L, blockMass v b) = 1 from hv]
  simp [hℓ]

theorem abs_blockMass_test_deviation_le_variation {v : BandVector W L} (hL : 0 < L)
    (hv : totalMass v = 1) (f : Fin L → ℝ) (hf : ∀ b, f b ∈ Set.Icc 0 1) :
    |∑ b : Fin L, (blockMass v b - (L : ℝ)⁻¹) * f b| ≤ blockMassVariation v := by
  let d (b : Fin L) := blockMass v b - (L : ℝ)⁻¹
  have hSum : ∑ b : Fin L, d b = 0 := sum_blockMass_deviation_eq_zero hL hv
  have hE : (∑ b : Fin L, d b * f b) = (∑ b : Fin L, d b * (2 * f b - 1)) / 2 := by
    have hTerm (b : Fin L) : d b * (2 * f b - 1) = 2 * (d b * f b) - d b := by ring
    simp_rw [hTerm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSum, sub_zero]
    ring
  change |∑ b : Fin L, d b * f b| ≤ (∑ b : Fin L, |d b|) / 2
  rw [hE, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  have hB : |2 * f b - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hf b).1], by linarith [(hf b).2]⟩
  simpa only [abs_mul, mul_one] using mul_le_mul_of_nonneg_left hB (abs_nonneg (d b))

def blockMassParticipationFailure (δ ε : ℝ) : Set (BandMatrix W L) :=
  bad δ (fun v ↦ max (blockMassVariation v - ε / 2) (normalizedBlockIPR v - (1 + ε ^ 2))) 0

theorem measurableSet_blockMassParticipationFailure (δ ε : ℝ) :
    MeasurableSet (blockMassParticipationFailure (W := W) (L := L) δ ε) :=
  measurableSet_bad ((continuous_blockMassVariation.sub continuous_const).max
    (continuous_normalizedBlockIPR.sub continuous_const))

theorem theorem1_1_blockMassParticipation (W L : ℕ → ℕ) (δ D : ℝ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hδ : 0 < δ) (hδ' : δ < 1) (hD : 0 < D)
    (hWide : Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, matrixLaw (W n) (L n) (blockMassParticipationFailure δ (ε n)) ≤
        ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) := by
  obtain ⟨ε, hε, hLim, hTail⟩ := (theorem1_1_vanishingError W L δ D hW hL hN hδ hδ' hD).2 hWide
  refine ⟨ε, hε, hLim, ?_⟩
  filter_upwards [hTail] with n hBound
  apply (measure_mono ?_).trans hBound
  intro A hA
  rw [blockMassParticipationFailure, mem_bad_iff] at hA
  obtain ⟨z, hz, v, hv, hEig, hFail⟩ := hA
  rw [mem_bad_iff]
  refine ⟨z, hz, v, hv, hEig, lt_max_of_lt_right (sub_pos.mpr ?_)⟩
  by_contra! hFlat
  have hPos : 0 < L n := by have := hL n; omega
  have hVar := blockMassVariation_le_of_relativeBlockError hPos (hε n).le hFlat
  have hIPR := (normalizedBlockIPR_bounds hPos hv (hε n).le hFlat).2
  exact (not_lt_of_ge (max_le (sub_nonpos.mpr hVar) (sub_nonpos.mpr hIPR))) hFail

end NHBandPoisson
