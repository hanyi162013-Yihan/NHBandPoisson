module

public import NHBandPoisson.AlignedAmplitudeParameters
public import NHBandPoisson.AmplitudeSiteForm

/-! The centered entry and mean of an actual amplitude row. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The amplitude covariance scale, common to the surviving rows of a block. -/
noncomputable def alignedAmplitudeScale (a : Fin W) (μ : Fin ℓ → ℝ) (k : Fin ℓ) : ℝ :=
  entryVariance W * alignedRowMass a μ (k, a)

/-- The own-block share is multiplied by this factor after spreading the rank-one mean. -/
noncomputable def alignedAmplitudeMultiplier (s : Finset (Site W ℓ)) (k : Fin ℓ) : ℝ :=
  3 * (W : ℝ) / (survivingBlockRows s k).card

theorem alignedAmplitudeScale_pos (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) (k : Fin ℓ) : 0 < alignedAmplitudeScale a μ k := by
  have hW : 0 < (W : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  rw [alignedAmplitudeScale, entryVariance_eq_inv_three_width]
  exact mul_pos (inv_pos.mpr (by positivity)) (alignedRowMass_pos a μ hμ (k, a))

theorem three_le_alignedAmplitudeMultiplier (a : Fin W) {s : Finset (Site W ℓ)}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin ℓ) :
    3 ≤ alignedAmplitudeMultiplier s k := by
  have hn : (0 : ℝ) < (survivingBlockRows s k).card :=
    by exact_mod_cast survivingBlockRows_card_pos a hs k
  have hW : ((survivingBlockRows s k).card : ℝ) ≤ W :=
    by exact_mod_cast survivingBlockRows_card_le s k
  exact (le_div_iff₀ hn).mpr (mul_le_mul_of_nonneg_left hW (by norm_num))

theorem alignedRowShare_self (a : Fin W) (μ : Fin ℓ → ℝ) (k : Fin ℓ) :
    alignedRowShare a μ (k, a) k = μ k / alignedRowMass a μ (k, a) := by
  simp [alignedRowShare, Adjacent]

theorem alignedAmplitudeScale_mul_share (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) {s : Finset (Site W ℓ)} (hs : s ∈ transverseDiagonalSubsets a) (k : Fin ℓ) :
    alignedAmplitudeScale a μ k *
      (alignedAmplitudeMultiplier s k * alignedRowShare a μ (k, a) k) =
      μ k / (survivingBlockRows s k).card := by
  have hW : (W : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt).ne'
  have hn : ((survivingBlockRows s k).card : ℝ) ≠ 0 :=
    by exact_mod_cast (survivingBlockRows_card_pos a hs k).ne'
  have hS := (alignedRowMass_pos a μ hμ (k, a)).ne'
  rw [alignedAmplitudeScale, alignedAmplitudeMultiplier, alignedRowShare_self, entryVariance_eq_inv_three_width]
  field_simp

/-- With the block amplitude extracted, the distinguished mean is the
linear form from the share coordinates. -/
theorem scaledAlignedMean_amplitudeSiteMean (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) (k j : Fin ℓ) :
    scaledAlignedMean b a z μ (k, a) (j, a) =
      (Real.sqrt (μ k) : ℂ) * amplitudeSiteMean b k (alignedRowShare a μ (k, a)) z j := by
  unfold scaledAlignedMean
  by_cases hj : j = b
  · subst j
    rw [scaledAlignedRowMean_at_pin b a z μ hb]
    simp [alignedVector, amplitudeSiteMean]
  · have hp : (j, a) ≠ (b, a) := fun h ↦ hj (congrArg Prod.fst h)
    rw [scaledAlignedRowMean_amplitude b a z μ (fun i ↦ (hμ i).le) hb _ _ rfl hp]
    simp [amplitudeSiteMean, alignedVector, hj, eq_comm (a := k) (b := j), mul_assoc]

private theorem complex_sqrt_sq (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

/-- The normalized centered covariance has the pinned share projection. -/
theorem centeredAlignedRowMoment_amplitude (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) (r : Site W ℓ) (j l : Fin ℓ) :
    let p := alignedRowShare a μ (r.1, a)
    let q (v : Fin ℓ) := (pinnedAmplitudeShare b p v : ℂ)
    centeredAlignedRowMoment b a z μ r (j, a) (l, a) =
      (alignedAmplitudeScale a μ r.1 : ℂ) * ((if j = l then q j else 0) - q j * q l) := by
  let k := r.1
  dsimp only
  have hr : centeredAlignedRowMoment b a z μ r = centeredAlignedRowMoment b a z μ (k, a) :=
    centeredAlignedRowMoment_eq_of_block_eq b a z μ hμ hb (r := r) (s := (k, a)) rfl
  rw [hr, centeredAlignedRowMoment_projection b a z μ hμ hb]
  change _ = (alignedAmplitudeScale a μ k : ℂ) *
    ((if j = l then (pinnedAmplitudeShare b (alignedRowShare a μ (k, a)) j : ℂ) else 0) -
      (pinnedAmplitudeShare b (alignedRowShare a μ (k, a)) j : ℂ) *
      (pinnedAmplitudeShare b (alignedRowShare a μ (k, a)) l : ℂ))
  by_cases hjb : j = b
  · subst j
    simp [pinnedAmplitudeShare]
  by_cases hlb : l = b
  · subst l
    simp [pinnedAmplitudeShare, hjb]
  have hjpin : (j, a) ≠ (b, a) := fun h ↦ hjb (congrArg Prod.fst h)
  have hlpin : (l, a) ≠ (b, a) := fun h ↦ hlb (congrArg Prod.fst h)
  by_cases hj : Adjacent k j
  · by_cases hl : Adjacent k l
    · simp only [pinnedAmplitudeShare, hjb, hlb, ite_false, ne_eq, not_false_eq_true, hj, hl, and_self,
        ite_true, alignedAmplitudeScale, alignedRowShare, alignedColumnFactors, alignedVector,
        Pi.single_eq_same, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_div, Prod.mk.injEq, and_true]
      let Sj := (Real.sqrt (μ j) : ℂ)
      let Sl := (Real.sqrt (μ l) : ℂ)
      let S := (alignedRowMass a μ (k, a) : ℂ)
      have hS : S ≠ 0 := by
        dsimp only [S]
        exact_mod_cast (alignedRowMass_pos a μ hμ (k, a)).ne'
      have hj2 : Sj ^ 2 = (μ j : ℂ) := complex_sqrt_sq _ (hμ j).le
      have hl2 : Sl ^ 2 = (μ l : ℂ) := complex_sqrt_sq _ (hμ l).le
      change Sj * Sl * ((entryVariance W : ℂ) * ((if j = l then 1 else 0) - Sj * Sl / S)) =
        (entryVariance W : ℂ) * S * ((if j = l then (μ j : ℂ) / S else 0) -
          ((μ j : ℂ) / S) * ((μ l : ℂ) / S))
      rw [← hj2, ← hl2]
      by_cases h : j = l
      · subst l
        simp only [ite_true, Sl, Sj, mul_div_assoc]
        field_simp
      · simp only [h, ite_false]
        field_simp
        ring
    · have hne : j ≠ l := fun h ↦ hl (h ▸ hj)
      simp [hne, pinnedAmplitudeShare, alignedRowShare, hjb, hlb, hjpin, hlpin, hj, hl]
  · simp [pinnedAmplitudeShare, alignedRowShare, hjb, hlb, hjpin, hlpin, hj]

/-- The normalized moment for a surviving amplitude row from block `k`. -/
noncomputable def normalizedAlignedAmplitudeMoment (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (s : Finset (Site W ℓ)) (k : Fin ℓ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  amplitudeSiteMoment b k (alignedRowShare a μ (k, a))
    (alignedAmplitudeMultiplier s k * alignedRowShare a μ (k, a) k) z

/-- The actual amplitude minor row factors into its scale and normalized moment. -/
theorem spreadAlignedMoments_amplitudeSubmatrix (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) {s : Finset (Site W ℓ)}
    (hs : s ∈ transverseDiagonalSubsets a) (r : {i : Site W ℓ // i ∉ s}) :
    (spreadAlignedMoments b a z μ s r).submatrix
        (fun j ↦ (survivingAmplitudeEquiv a hs j).val)
        (fun j ↦ (survivingAmplitudeEquiv a hs j).val) =
      alignedAmplitudeScale a μ r.val.1 • normalizedAlignedAmplitudeMoment b a z μ s r.val.1 := by
  let k := r.val.1
  let n := (survivingBlockRows s k).card
  let p := alignedRowShare a μ (k, a)
  let v := amplitudeSiteMean b k p z
  let q (j : Fin ℓ) := (pinnedAmplitudeShare b p j : ℂ)
  let S := alignedAmplitudeScale a μ k
  let β := alignedAmplitudeMultiplier s k * p k
  have hnorm : (S : ℂ) * (β : ℂ) = (μ k : ℂ) / (n : ℂ) := by
    exact_mod_cast alignedAmplitudeScale_mul_share a μ hμ hs k
  ext j l
  change centeredAlignedRowMoment b a z μ r.val (j, a) (l, a) +
      (n : ℂ)⁻¹ * (scaledAlignedMean b a z μ (k, a) (j, a) *
        conj (scaledAlignedMean b a z μ (k, a) (l, a))) = _
  rw [centeredAlignedRowMoment_amplitude b a z μ hμ hb,
    scaledAlignedMean_amplitudeSiteMean b a z μ hμ hb,
    scaledAlignedMean_amplitudeSiteMean b a z μ hμ hb]
  simp only [Matrix.smul_apply, normalizedAlignedAmplitudeMoment, amplitudeSiteMoment, Matrix.add_apply,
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
      _ = _ := by rw [complex_sqrt_sq _ (hμ k).le]
  rw [hmean]
  ring

/-- The normalized moments satisfy the spectral lower bound needed in C.2. -/
theorem normalizedAlignedAmplitudeMoment_sub_spectral_posSemidef
    (b : Fin ℓ) (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) {s : Finset (Site W ℓ)}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin ℓ) :
    (normalizedAlignedAmplitudeMoment b a z μ s k -
      coordinateMoment b ((alignedAmplitudeMultiplier s k * alignedRowShare a μ (k, a) k /
        (4 * (W : ℝ)) : ℝ) : ℂ)).PosSemidef := by
  let p := alignedRowShare a μ (k, a)
  let ν := alignedAmplitudeMultiplier s k
  have hp := alignedRowShare_nonneg a μ hμ (k, a)
  have hν := three_le_alignedAmplitudeMultiplier a hs k
  have hW : 0 < (W : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hN : 1 ≤ ((survivingBlockRows s k).card : ℝ) := by
    exact_mod_cast survivingBlockRows_card_pos a hs k
  have hνW : ν ≤ 3 * (W : ℝ) := div_le_self (by positivity) hN
  unfold normalizedAlignedAmplitudeMoment
  apply amplitudeSiteMoment_sub_spectral_posSemidef b k p hp (sum_alignedRowShare a μ hμ _) hν
  · exact div_nonneg (mul_nonneg (by linarith only [hν]) (hp k)) (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < 4 * (W : ℝ))).mpr
    calc
      ν * p k ≤ (3 * (W : ℝ)) * p k := mul_le_mul_of_nonneg_right hνW (hp k)
      _ = (3 / 4 : ℝ) * p k * (4 * (W : ℝ)) := by ring
  · exact hz

end NHBandPoisson
