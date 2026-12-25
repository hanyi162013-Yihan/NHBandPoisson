module

public import NHBandPoisson.ReferencePositiveChoice

/-! Express the reference prefactor as a positive sum with uniform log slopes. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The amplitude selection, spectral row, and deleted bond indexing one term. -/
abbrev AlignedReferenceIndex (a : Fin W) (n : ℕ) :=
  AlignedMinorChoice a n × Fin (n + 1) × Fin (n + 1)

def referenceMatching (a : Fin W) (t : AlignedReferenceIndex a n) : Prop :=
  ∃ σ, DeletedBondMatching (amplitudeChoiceBlock a t.1 ∘ t.2.1.succAbove) t.2.2 σ

/-- Infeasible terms have coefficient zero. -/
noncomputable def activeReferenceCoefficient (a : Fin W) (z : ℂ) (t : AlignedReferenceIndex a n) : ℝ := by
  classical
  exact if referenceMatching a t then alignedReferenceTermCoefficient a t.1 t.2.1 z else 0

/-- The outward slots are fixed by the feasible row labels. -/
noncomputable def referenceTermSlots (a : Fin W) (t : AlignedReferenceIndex a n) :
    Fin (n + 1) → Finset (Fin 3) := by
  classical
  exact if h : referenceMatching a t then
    assignedBondNeighbors (amplitudeChoiceBlock a t.1 ∘ t.2.1.succAbove) t.2.2 (Classical.choose h)
    else fun _ ↦ ∅

theorem own_slot_notMem_referenceTermSlots (a : Fin W) (t : AlignedReferenceIndex a n) (k : Fin (n + 1)) :
    1 ∉ referenceTermSlots a t k := by
  classical
  unfold referenceTermSlots
  split_ifs
  · exact own_slot_notMem_assignedBondNeighbors _ _ _ _
  · exact Finset.notMem_empty _

theorem activeReferenceCoefficient_nonneg (a : Fin W) (z : ℂ) (t : AlignedReferenceIndex a n) :
    0 ≤ activeReferenceCoefficient a z t := by
  classical
  unfold activeReferenceCoefficient
  split_ifs
  · exact alignedReferenceTermCoefficient_nonneg a t.1 t.2.1 z
  · exact le_rfl

/-- The positive reference prefactor on the increment hyperplane. -/
noncomputable def positiveRingReference (a : Fin W) (z : ℂ) (y : RingIncrements (n + 1)) : ℝ :=
  ∑ t : AlignedReferenceIndex a n, activeReferenceCoefficient a z t *
    referenceCycleTerm y (amplitudeChoiceBlock a t.1 t.2.1) t.2.2 (referenceTermSlots a t)
      (alignedAmplitudeMultiplier t.1.1.val) (‖z‖ ^ 2)

theorem term_positiveRingReference_nonneg (a : Fin W) (z : ℂ) (y : RingIncrements (n + 1))
    (t : AlignedReferenceIndex a n) :
    0 ≤ activeReferenceCoefficient a z t *
      referenceCycleTerm y (amplitudeChoiceBlock a t.1 t.2.1) t.2.2 (referenceTermSlots a t)
        (alignedAmplitudeMultiplier t.1.1.val) (‖z‖ ^ 2) := by
  apply mul_nonneg (activeReferenceCoefficient_nonneg a z t)
  exact (referenceCycleTerm_pos _ _ _ _ _ _ (own_slot_notMem_referenceTermSlots a t)
    (fun i ↦ (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_alignedAmplitudeMultiplier a t.1.1.property i))
    (sq_nonneg _)).le

theorem positiveRingReference_pos (a : Fin W) (z : ℂ) (y : RingIncrements (n + 1)) :
    0 < positiveRingReference a z y := by
  classical
  obtain ⟨r, σ, hσ⟩ := exists_canonical_deletedBondMatching a n
  let t : AlignedReferenceIndex a n := (canonicalAlignedMinorChoice a n, r, Fin.last n)
  have h : referenceMatching a t := ⟨σ, hσ⟩
  have hw : 0 < activeReferenceCoefficient a z t := by
    unfold activeReferenceCoefficient
    rw [ite_eq_left h]
    exact alignedReferenceTermCoefficient_canonical_pos a r z
  unfold positiveRingReference
  refine lt_of_lt_of_le (mul_pos hw ?_) (Finset.single_le_sum
    (fun u _ ↦ term_positiveRingReference_nonneg a z y u) (Finset.mem_univ t))
  exact referenceCycleTerm_pos _ _ _ _ _ _ (own_slot_notMem_referenceTermSlots a t)
    (fun i ↦ (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_alignedAmplitudeMultiplier a t.1.1.property i))
    (sq_nonneg _)

/-- The auxiliary prefactor from the actual amplitude moments equals the
sum of the explicit positive local terms. -/
theorem alignedPrefactorReference_eq_positiveRingReference (hn : 3 ≤ n + 1)
    (a : Fin W) (z : ℂ) (x : Fin n → ℝ) :
    alignedPrefactorReference a z (pinnedProfileMass x) = positiveRingReference a z (pinnedIncrementEquiv n x) := by
  classical
  let μ := pinnedProfileMass x
  unfold alignedPrefactorReference alignedPrefactorReferenceSum alignedCycleAmplitudeReference
    cycleAmplitudeReference positiveRingReference
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_div, mul_assoc]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro e _
  let t : AlignedReferenceIndex a n := (c, r, e)
  let block := amplitudeChoiceBlock a c ∘ r.succAbove
  let A := normalizedAlignedBondMoment a μ c.1.val z
  change alignedChoiceWeight a c z * (amplitudeChoiceScale a c μ *
      (alignedSpectralWeight a μ c.1.val (amplitudeChoiceBlock a c r) *
        (determinantMoment (deleteEdgeMoments (A ∘ block) e)).re)) / (∏ j, μ j) =
    activeReferenceCoefficient a z t * referenceCycleTerm (pinnedIncrementEquiv n x)
      (amplitudeChoiceBlock a c r) e (referenceTermSlots a t) (alignedAmplitudeMultiplier c.1.val) (‖z‖ ^ 2)
  by_cases h : referenceMatching a t
  · simp only [activeReferenceCoefficient, referenceTermSlots, ite_eq_left h, dite_eq_left h]
    simpa only [mul_assoc] using
      alignedReferenceTerm_eq_factor hn a c r e z x (Classical.choose h) (Classical.choose_spec h)
  · have hz : determinantMoment (deleteEdgeMoments (A ∘ block) e) = 0 :=
      determinantMoment_deletedBond_eq_zero_of_no_matching A block e
        (normalizedAlignedBondMoment_support hn a μ c.1.val z) h
    simp only [hz, Complex.zero_re, mul_zero, zero_div, activeReferenceCoefficient, ite_eq_right h, zero_mul]

/-- The logarithm of the reference has width-independent slopes. -/
theorem log_positiveRingReference_sub_le (a : Fin W) (z : ℂ) (y y' : RingIncrements (n + 1)) :
    Real.log (positiveRingReference a z y) - Real.log (positiveRingReference a z y') ≤
      15 * ∑ i, |y.val i - y'.val i| := by
  apply log_sum_referenceCycleTerm_sub_le (activeReferenceCoefficient a z)
    (activeReferenceCoefficient_nonneg a z) (fun t ↦ amplitudeChoiceBlock a t.1 t.2.1)
    (fun t ↦ t.2.2) (referenceTermSlots a) (fun t ↦ alignedAmplitudeMultiplier t.1.1.val)
    (‖z‖ ^ 2) (sq_nonneg _) (own_slot_notMem_referenceTermSlots a)
  · exact fun t i ↦ (by norm_num : (0 : ℝ) ≤ 3).trans
      (three_le_alignedAmplitudeMultiplier a t.1.1.property i)
  · exact positiveRingReference_pos a z y
  · exact positiveRingReference_pos a z y'

end NHBandPoisson
