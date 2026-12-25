module

public import NHBandPoisson.BulkBlockMassParticipation
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The entropy deficit from uniform block mass is bounded by the
quadratic deviation of the normalized block masses. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W L : ℕ}

def blockMassEntropy (v : BandVector W L) : ℝ :=
  -∑ b : Fin L, blockMass v b * Real.log (blockMass v b)

def blockMassEntropyDeficit (v : BandVector W L) : ℝ :=
  (∑ b : Fin L, ((L : ℝ) * blockMass v b) * Real.log ((L : ℝ) * blockMass v b)) / L

theorem continuous_blockMassEntropyDeficit : Continuous (blockMassEntropyDeficit (W := W) (L := L)) :=
  (continuous_finsetSum _ fun b _ ↦
    Real.continuous_mul_log.comp (continuous_const.mul (continuous_blockMass b))).div_const L

theorem blockMassEntropyDeficit_eq_log_sub_entropy {v : BandVector W L} (hL : 0 < L)
    (hv : totalMass v = 1) : blockMassEntropyDeficit v = Real.log L - blockMassEntropy v := by
  have hℓ : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold blockMassEntropyDeficit blockMassEntropy
  rw [Finset.sum_div]
  have hTerm (b : Fin L) :
      ((L : ℝ) * blockMass v b) * Real.log ((L : ℝ) * blockMass v b) / L =
        Real.log L * blockMass v b + blockMass v b * Real.log (blockMass v b) := by
    by_cases h : blockMass v b = 0
    · simp [h]
    · rw [Real.log_mul hℓ h]
      field_simp
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ b : Fin L, blockMass v b) = 1 from hv, mul_one, sub_neg_eq_add]

theorem blockMassEntropyDeficit_bounds {v : BandVector W L} (hL : 0 < L) (hv : totalMass v = 1) :
    0 ≤ blockMassEntropyDeficit v ∧ blockMassEntropyDeficit v ≤ normalizedBlockIPR v - 1 := by
  have hℓ : 0 < (L : ℝ) := by exact_mod_cast hL
  let x (b : Fin L) := (L : ℝ) * blockMass v b
  have hX (b : Fin L) : 0 ≤ x b := mul_nonneg hℓ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hMass : (∑ b : Fin L, blockMass v b) = 1 := hv
  constructor
  · have hSum : (∑ b : Fin L, (x b - 1)) = 0 := by
      change (∑ b : Fin L, ((L : ℝ) * blockMass v b - 1)) = 0
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hMass]
      simp
    apply div_nonneg _ hℓ.le
    rw [← hSum]
    exact Finset.sum_le_sum (fun b _ ↦ Real.self_sub_one_le_mul_log (hX b))
  · have hTerm (b : Fin L) : x b * Real.log (x b) ≤ x b * (x b - 1) := by
      by_cases h : x b = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (lt_of_le_of_ne (hX b) (Ne.symm h))) (hX b)
    calc
      blockMassEntropyDeficit v ≤ (∑ b : Fin L, x b * (x b - 1)) / L :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ ↦ hTerm b) hℓ.le
      _ = normalizedBlockIPR v - 1 := by
        have hExpand (b : Fin L) : x b * (x b - 1) =
            (L : ℝ) * ((L : ℝ) * blockMass v b ^ 2 - blockMass v b) := by
          dsimp [x]
          ring
        simp_rw [hExpand]
        rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hℓ.ne', Finset.sum_sub_distrib, ← Finset.mul_sum,
          hMass, normalizedBlockIPR]

theorem theorem1_1_blockMassEntropy (W L : ℕ → ℕ) (δ D : ℝ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hδ : 0 < δ) (hδ' : δ < 1) (hD : 0 < D)
    (hWide : Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, matrixLaw (W n) (L n) (bad δ blockMassEntropyDeficit (ε n ^ 2)) ≤
        ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) := by
  obtain ⟨ε, hε, hLim, hTail⟩ := theorem1_1_blockMassParticipation W L δ D hW hL hN hδ hδ' hD hWide
  refine ⟨ε, hε, hLim, ?_⟩
  filter_upwards [hTail] with n hBound
  apply (measure_mono ?_).trans hBound
  intro A hA
  rw [mem_bad_iff] at hA
  obtain ⟨z, hz, v, hv, hEig, hFail⟩ := hA
  rw [blockMassParticipationFailure, mem_bad_iff]
  have hPos : 0 < L n := by have := hL n; omega
  have hE := (blockMassEntropyDeficit_bounds hPos hv).2
  exact ⟨z, hz, v, hv, hEig, lt_max_of_lt_right (by linarith)⟩

end NHBandPoisson
