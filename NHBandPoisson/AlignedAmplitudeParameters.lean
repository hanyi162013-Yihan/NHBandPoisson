module

public import NHBandPoisson.AlignedMinorExpansion

/-! The normalization parameters and common index set of the amplitude minors. -/

@[expose] public section

open scoped BigOperators Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem entryVariance_eq_inv_three_width (W : ℕ) :
    entryVariance W = (3 * (W : ℝ))⁻¹ := by
  unfold entryVariance
  simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
  rw [show (6 : ℝ) * W = 2 * (3 * W) by ring, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    mul_one]

theorem alignedRowMass_pos (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) (r : Site W ℓ) : 0 < alignedRowMass a μ r :=
  rowCoefficients_norm_sq_pos_aligned a μ hμ r

theorem alignedRowShare_nonneg (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) (r : Site W ℓ) (k : Fin ℓ) :
    0 ≤ alignedRowShare a μ r k := by
  unfold alignedRowShare
  split_ifs
  · exact div_nonneg (hμ k).le (alignedRowMass_pos a μ hμ r).le
  · exact le_rfl

theorem sum_alignedRowShare (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) (r : Site W ℓ) :
    ∑ k, alignedRowShare a μ r k = 1 := by
  have hs : (∑ k, alignedRowShare a μ r k) =
      (∑ k, if Adjacent r.1 k then μ k else 0) / alignedRowMass a μ r := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : Adjacent r.1 k <;> simp [alignedRowShare, hk]
  rw [hs, ← alignedRowMass_eq_supportedMass a μ (fun k ↦ (hμ k).le) r,
    div_self (alignedRowMass_pos a μ hμ r).ne']

theorem amplitude_site_survives (a : Fin W) {s : Finset (Site W ℓ)}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin ℓ) : (k, a) ∉ s := by
  intro h
  exact (Finset.mem_filter.mp hs).2 (k, a) h rfl

/-- There is one surviving amplitude coordinate per block. -/
def survivingAmplitudeEquiv (a : Fin W) {s : Finset (Site W ℓ)}
    (hs : s ∈ transverseDiagonalSubsets a) : Fin ℓ ≃ {r // r ∈ survivingAmplitudeColumns a s} where
  toFun k := ⟨⟨(k, a), amplitude_site_survives a hs k⟩, by simp [survivingAmplitudeColumns]⟩
  invFun r := r.val.val.1
  left_inv _ := rfl
  right_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (Finset.mem_filter.mp r.property).2.symm

theorem survivingBlockRows_card_pos (a : Fin W) {s : Finset (Site W ℓ)}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin ℓ) :
    0 < (survivingBlockRows s k).card := by
  apply Finset.card_pos.mpr
  exact ⟨⟨(k, a), amplitude_site_survives a hs k⟩, by simp [survivingBlockRows]⟩

theorem survivingBlockRows_card_le (s : Finset (Site W ℓ)) (k : Fin ℓ) :
    (survivingBlockRows s k).card ≤ W := by
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin W)))
    (s := survivingBlockRows s k) (fun r ↦ r.val.2) (fun _ _ ↦ by simp)
    (fun r hr t ht h ↦ Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2.symm) h))
  simpa only [Finset.card_univ, Fintype.card_fin] using h

end NHBandPoisson
