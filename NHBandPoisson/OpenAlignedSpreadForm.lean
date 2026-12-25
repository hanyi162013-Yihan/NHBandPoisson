module

public import NHBandPoisson.OpenAlignedDiagonalExpansion

/-! After spreading, the surviving rows separate into an amplitude moment
and a diagonal transverse covariance. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem openAlignedScale_mul_share (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) {s : Finset (Site W ℓ)} (hs : s ∈ transverseDiagonalSubsets a) (k : Fin ℓ) :
    openAlignedScale (W := W) μ k * (alignedAmplitudeMultiplier s k * openAlignedShare μ k k) =
      μ k / (survivingBlockRows s k).card := by
  have hW : (W : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt).ne'
  have hn : ((survivingBlockRows s k).card : ℝ) ≠ 0 := by
    exact_mod_cast (survivingBlockRows_card_pos a hs k).ne'
  have hS := (openAlignedMass_pos μ hμ k).ne'
  rw [openAlignedScale,alignedAmplitudeMultiplier,openAlignedShare_self,entryVariance_eq_inv_three_width]
  field_simp

/-- The normalized moment for a surviving amplitude row from block `k`. -/
noncomputable def openNormalizedAmplitudeMoment (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (s : Finset (Site W ℓ)) (k : Fin ℓ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  amplitudeSiteMoment b k (openAlignedShare μ k)
    (alignedAmplitudeMultiplier s k * openAlignedShare μ k k) z

/-- The actual amplitude minor row factors into its scale and normalized moment. -/
theorem openSpreadAlignedMoments_amplitude (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) {s : Finset (Site W ℓ)}
    (hs : s ∈ transverseDiagonalSubsets a) (r : {i : Site W ℓ // i ∉ s}) (j l : Fin ℓ) :
    openSpreadAlignedMoments b a z μ s r (survivingAmplitudeEquiv a hs j).val (survivingAmplitudeEquiv a hs l).val =
      (openAlignedScale (W := W) μ r.val.1 : ℂ) * openNormalizedAmplitudeMoment b a z μ s r.val.1 j l := by
  let k := r.val.1
  let n := (survivingBlockRows s k).card
  let p := openAlignedShare μ k
  let v := amplitudeSiteMean b k p z
  let q (j : Fin ℓ) := (pinnedAmplitudeShare b p j : ℂ)
  let S := openAlignedScale (W := W) μ k
  let β := alignedAmplitudeMultiplier s k * p k
  have hnorm : (S : ℂ) * (β : ℂ) = (μ k : ℂ) / (n : ℂ) := by
    exact_mod_cast openAlignedScale_mul_share a μ hμ hs k
  change openCenteredAlignedMoment b a μ r.val (j, a) (l, a) +
      (n : ℂ)⁻¹ * (openScaledAlignedMean b a z μ (k, a) (j, a) *
        conj (openScaledAlignedMean b a z μ (k, a) (l, a))) = _
  rw [openCenteredAlignedMoment_amplitude b a μ hμ,
    openScaledAlignedMean_amplitude b a z μ hμ hb,
    openScaledAlignedMean_amplitude b a z μ hμ hb]
  simp only [openNormalizedAmplitudeMoment, amplitudeSiteMoment, Matrix.add_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Complex.real_smul,
    Pi.star_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
  change (S : ℂ) * ((if j = l then q j else 0) - q j * q l) +
      (n : ℂ)⁻¹ * (((Real.sqrt (μ k) : ℂ) * v j) * ((Real.sqrt (μ k) : ℂ) * conj (v l))) =
      (S : ℂ) * (((if j = l then q j else 0) - q j * q l) + (β : ℂ) * (v j * conj (v l)))
  have hmean : (n : ℂ)⁻¹ *
        (((Real.sqrt (μ k) : ℂ) * v j) * ((Real.sqrt (μ k) : ℂ) * conj (v l))) =
      ((S : ℂ) * (β : ℂ)) * (v j * conj (v l)) := by
    rw [hnorm]
    calc
      _ = ((Real.sqrt (μ k) : ℂ) ^ 2 / (n : ℂ)) * (v j * conj (v l)) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt (hμ k).le]
  rw [hmean]
  ring

theorem openSpreadAlignedMoments_transverse (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (s : Finset (Site W ℓ))
    (r c d : {i : Site W ℓ // i ∉ s}) (hc : c.val.2 ≠ a) (hd : d.val.2 ≠ a) :
    openSpreadAlignedMoments b a z μ s r c d =
      if c=d ∧ OpenAdjacent r.val.1 c.val.1 then (entryVariance W : ℂ) else 0 := by
  have h : c.val=d.val ↔ c=d := ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
  simp only [openSpreadAlignedMoments, Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, openCenteredAlignedMoment_transverse b a μ hμ _ _ _ hc hd,
    openScaledAlignedMean_amplitude_transverse b a z μ _ _ hc,
    zero_mul, smul_zero, add_zero, h]

theorem openSpreadAlignedMoments_mixed (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (s : Finset (Site W ℓ))
    (r c d : {i : Site W ℓ // i ∉ s}) (h : c.val.2=a ∧ d.val.2≠a ∨ c.val.2≠a ∧ d.val.2=a) :
    openSpreadAlignedMoments b a z μ s r c d = 0 := by
  simp only [openSpreadAlignedMoments, Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, openCenteredAlignedMoment_mixed b a μ hμ _ _ _ h, zero_add]
  rcases h with ⟨_,hd⟩ | ⟨hc,_⟩
  · simp [openScaledAlignedMean_amplitude_transverse b a z μ _ _ hd]
  · simp [openScaledAlignedMean_amplitude_transverse b a z μ _ _ hc]

end NHBandPoisson
