module

public import NHBandPoisson.AlignedMinorChoices

/-! Sum the amplitude comparisons with the exact nonnegative transverse weights. -/

@[expose] public section

open scoped BigOperators Matrix ENNReal ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

/-- The product of the amplitude scales extracted from the chosen rows. -/
noncomputable def amplitudeChoiceScale (a : Fin W) (c : AlignedMinorChoice a n)
    (μ : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i, alignedAmplitudeScale a μ (amplitudeChoiceBlock a c i)

theorem amplitudeChoiceScale_nonneg (a : Fin W) (c : AlignedMinorChoice a n)
    (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j) : 0 ≤ amplitudeChoiceScale a c μ :=
  Finset.prod_nonneg fun _ _ ↦ (alignedAmplitudeScale_pos a μ hμ _).le

private theorem sum_dite_eq_sum_choices {I R : Type*} [Fintype I] [AddCommMonoid R]
    (P : I → Prop) [DecidablePred P] (f : ∀ i, P i → R) :
    (∑ i, if h : P i then f i h else 0) = ∑ i : {j // P j}, f i.val i.property := by
  let F (i : I) := if h : P i then f i h else 0
  have h := Fintype.sum_subtype_add_sum_subtype P F
  have ht : (∑ i : {j // P j}, F i.val) = ∑ i : {j // P j}, f i.val i.property := by
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.property
  have hf : (∑ i : {j // ¬P j}, F i.val) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ dite_eq_right i.property
  rw [ht, hf, add_zero] at h
  exact h.symm

theorem re_alignedMinorExpansion_eq_sum_choices (b : Fin (n + 1)) (a : Fin W) (z : ℂ)
    (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j) (hb : μ b = 1) :
    (alignedMinorExpansion b a z μ).re =
      ∑ c : AlignedMinorChoice a n, alignedChoiceWeight a c z * amplitudeChoiceScale a c μ *
        (determinantMoment (fun i ↦ normalizedAlignedAmplitudeMoment b a z μ c.1.val
          (amplitudeChoiceBlock a c i))).re := by
  unfold alignedMinorExpansion
  rw [Complex.re_sum, Fintype.sum_sigma]
  rw [Finset.sum_subtype (p := fun s ↦ s ∈ transverseDiagonalSubsets a) _ (fun _ ↦ Iff.rfl)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
  let P (rows : Finset {i : Site W (n + 1) // i ∉ s.val}) :=
    rows.card = (survivingAmplitudeColumns a s.val).card
  have h (rows : Finset {i : Site W (n + 1) // i ∉ s.val}) :
      ((‖z‖ ^ 2) ^ s.val.card) *
        (if h : P rows then assignedMinorProduct
          (fun r ↦ maskMoment (survivingAmplitudeColumns a s.val) (spreadAlignedMoments b a z μ s.val r))
          (transverseMinorMoments a s.val) rows (survivingAmplitudeColumns a s.val) h else 0).re =
      if h : P rows then (‖z‖ ^ 2) ^ s.val.card *
        (assignedMinorProduct
          (fun r ↦ maskMoment (survivingAmplitudeColumns a s.val) (spreadAlignedMoments b a z μ s.val r))
          (transverseMinorMoments a s.val) rows (survivingAmplitudeColumns a s.val) h).re else 0 := by
    by_cases h : P rows <;> simp [h]
  rw [Finset.sum_congr rfl (fun rows _ ↦ h rows), sum_dite_eq_sum_choices]
  apply Finset.sum_congr rfl
  intro r _
  let c : AlignedMinorChoice a n := ⟨s, r⟩
  rw [re_assignedMinorProduct_aligned a c b z μ hμ hb]
  simp only [alignedChoiceWeight, amplitudeChoiceScale, c]
  ring

/-- The unnormalized reference sum in Appendix C. -/
noncomputable def alignedPrefactorReferenceSum (a : Fin W) (z : ℂ) (μ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ c : AlignedMinorChoice a n,
    alignedChoiceWeight a c z * amplitudeChoiceScale a c μ *
      alignedCycleAmplitudeReference a μ c.1.val z (amplitudeChoiceBlock a c)

/-- The reference sum after restoring the pinned product of masses. -/
noncomputable def alignedPrefactorReference (a : Fin W) (z : ℂ) (μ : Fin (n + 1) → ℝ) : ℝ :=
  alignedPrefactorReferenceSum a z μ / ∏ j, μ j

theorem alignedPrefactorReference_nonneg (hn : 3 ≤ n + 1) (a : Fin W) (z : ℂ)
    (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j) :
    0 ≤ alignedPrefactorReference a z μ := by
  apply div_nonneg _ (Finset.prod_nonneg (fun j _ ↦ (hμ j).le))
  apply Finset.sum_nonneg
  intro c _
  exact mul_nonneg (mul_nonneg (alignedChoiceWeight_nonneg a c z) (amplitudeChoiceScale_nonneg a c μ hμ))
    (alignedCycleAmplitudeReference_nonneg hn a μ hμ c.1.property z (amplitudeChoiceBlock a c))

theorem alignedMinorExpansion_le_reference (hn : 3 ≤ n + 1) (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j) (hpin : μ 0 = 1) :
    (alignedMinorExpansion 0 a z μ).re ≤ (n + 1 : ℝ) ^ 2 * alignedPrefactorReferenceSum a z μ := by
  rw [re_alignedMinorExpansion_eq_sum_choices _ _ _ _ hμ hpin, alignedPrefactorReferenceSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have h := mul_le_mul_of_nonneg_left
    (determinantMoment_le_alignedCycleAmplitudeReference hn a μ hμ c.1.property z hz (amplitudeChoiceBlock a c))
    (mul_nonneg (alignedChoiceWeight_nonneg a c z) (amplitudeChoiceScale_nonneg a c μ hμ))
  simpa only [mul_left_comm ((n + 1 : ℝ) ^ 2)] using h

theorem alignedPrefactorReferenceSum_le_minorExpansion (hn : 3 ≤ n + 1) (a : Fin W) (z : ℂ)
    (hz : ‖z‖ ≤ 1) (x : Fin n → ℝ)
    {η : ℝ} (hy : ∀ e, |(pinnedIncrementEquiv n x).val e| ≤ η) :
    alignedPrefactorReferenceSum a z (pinnedProfileMass x) ≤
      ((n + 1 : ℝ) * ((1 + 3 * (W : ℝ)) / ringShareFloor η ^ 2) ^ 4 * (4 * (W : ℝ))) *
        (alignedMinorExpansion 0 a z (pinnedProfileMass x)).re := by
  rw [re_alignedMinorExpansion_eq_sum_choices _ _ _ _ (pinnedProfileMass_pos x) rfl,
    alignedPrefactorReferenceSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have h := mul_le_mul_of_nonneg_left
    (alignedCycleAmplitudeReference_le_determinantMoment hn a x c.1.property z hz hy (amplitudeChoiceBlock a c))
    (mul_nonneg (alignedChoiceWeight_nonneg a c z) (amplitudeChoiceScale_nonneg a c _ (pinnedProfileMass_pos x)))
  convert h using 1
  ring

/-- The actual density prefactor is bounded above by the reference everywhere. -/
theorem profileJacobian_le_alignedPrefactorReference (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (x : Fin n → ℝ) :
    profileJacobian m n (z, x) ≤ ENNReal.ofReal ((n + 1 : ℝ) ^ 2) *
      ENNReal.ofReal (alignedPrefactorReference (0 : Fin (m + 2)) z (pinnedProfileMass x)) := by
  rw [profileJacobian_eq_alignedMinorExpansion, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [alignedPrefactorReference, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (alignedMinorExpansion_le_reference hn _ z hz _ (pinnedProfileMass_pos x) rfl)
    (Finset.prod_nonneg fun j _ ↦ (pinnedProfileMass_pos x j).le)

/-- On the cube the reference prefactor is at most a polynomial multiple
of the actual density prefactor. -/
theorem alignedPrefactorReference_le_profileJacobian (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (x : Fin n → ℝ)
    {η : ℝ} (hy : ∀ e, |(pinnedIncrementEquiv n x).val e| ≤ η) :
    ENNReal.ofReal (alignedPrefactorReference (0 : Fin (m + 2)) z (pinnedProfileMass x)) ≤
      ENNReal.ofReal ((n + 1 : ℝ) * ((1 + 3 * ((m + 2 : ℕ) : ℝ)) / ringShareFloor η ^ 2) ^ 4 *
        (4 * ((m + 2 : ℕ) : ℝ))) * profileJacobian m n (z, x) := by
  rw [profileJacobian_eq_alignedMinorExpansion, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [alignedPrefactorReference, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (alignedPrefactorReferenceSum_le_minorExpansion hn _ z hz x hy)
    (Finset.prod_nonneg fun j _ ↦ (pinnedProfileMass_pos x j).le)

end NHBandPoisson
