module

public import NHBandPoisson.ThresholdProfileSplitting
public import NHBandPoisson.ProfileAnnulusCounting

/-! Shell counting with the threshold event of Theorem 1.4.
The existing overlapping cyclic cutoffs replace a partition into cells. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {n : ℕ}

/-- Average over the anchor with weights given by the profile itself. -/
noncomputable def profileThresholdMass (x : Fin n → ℝ)
    (S : Fin (n + 1) → Finset (Fin (n + 1))) (u : ℝ) : ℝ :=
  ∑ i, thresholdShare u (normalizedProfileBlockMass x i) (normalizedProfileShare x (S i))

def profileShell (r : ℕ) (i : Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ 4 * r ≤ cyclicBlockDistance i j ∧ cyclicBlockDistance i j < 8 * r

def profileDistant (r : ℕ) (i : Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ 4 * r ≤ cyclicBlockDistance i j

theorem thresholdShare_nonneg {a : ℝ} (u b : ℝ) (ha : 0 ≤ a) :
    0 ≤ thresholdShare u a b := by
  unfold thresholdShare
  split <;> simp [ha]

theorem profileThresholdMass_nonneg (x : Fin n → ℝ)
    (S : Fin (n + 1) → Finset (Fin (n + 1))) (u : ℝ) :
    0 ≤ profileThresholdMass x S u :=
  Finset.sum_nonneg fun i _ ↦ thresholdShare_nonneg _ _ (normalizedProfileBlockMass_nonneg x i)

theorem measurable_profileThresholdMass (S : Fin (n + 1) → Finset (Fin (n + 1))) (u : ℝ) :
    Measurable fun x : Fin n → ℝ ↦ profileThresholdMass x S u :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_thresholdShare u
    (continuous_normalizedProfileBlockMass i).measurable
    (continuous_normalizedProfileShare (S i)).measurable

theorem profileThresholdMass_empty (x : Fin n → ℝ)
    (S : Fin (n + 1) → Finset (Fin (n + 1))) {u : ℝ} (hu : 0 < u)
    (hS : ∀ i, S i = ∅) : profileThresholdMass x S u = 0 := by
  simp [profileThresholdMass, thresholdShare, hS, normalizedProfileShare_eq_sum, not_le.mpr hu]

theorem profileThresholdMass_shell_cover (x : Fin n → ℝ) {r : ℕ} (hr : r < n + 1) (u : ℝ) :
    (r + 1 : ℝ) * profileThresholdMass x (profileShell r) u ≤
      ∑ c : Fin (n + 1), thresholdShare u (normalizedProfileShare x (cyclicBlockBall c r))
        (normalizedProfileShare x (cyclicCutoffBand c r)) := by
  let S (c : Fin (n + 1)) := cyclicBlockBall c r
  let w (i : Fin (n + 1)) := thresholdShare u (normalizedProfileBlockMass x i)
    (normalizedProfileShare x (profileShell r i))
  have hw (i : Fin (n + 1)) : 0 ≤ w i :=
    thresholdShare_nonneg _ _ (normalizedProfileBlockMass_nonneg x i)
  calc
    _ ≤ ∑ c, ∑ i ∈ S c, w i := by
      change (r + 1 : ℝ) * (∑ i, w i) ≤ _
      rw [sum_over_cover_eq_weighted_counts, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (hw i)
      have hsub : cyclicBlockBall i r ⊆ Finset.univ.filter fun c ↦ i ∈ S c := by
        intro c hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [mem_cyclicBlockBall, cyclicBlockDistance_comm, ← mem_cyclicBlockBall]
        exact hi
      exact_mod_cast (card_cyclicBlockBall_ge i hr).trans (Finset.card_le_card hsub)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      by_cases h : u ≤ normalizedProfileShare x (cyclicCutoffBand c r)
      · simp only [thresholdShare, h, ↓reduceIte]
        rw [normalizedProfileShare_eq_sum]
        apply Finset.sum_le_sum
        intro i _
        unfold w thresholdShare
        split
        · exact le_rfl
        · exact normalizedProfileBlockMass_nonneg x i
      · simp only [thresholdShare, h, ↓reduceIte]
        apply Finset.sum_nonpos
        intro i hi
        have hsub : profileShell r i ⊆ cyclicCutoffBand c r := by
          intro j hj
          obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hj).2
          exact cyclicCutoffBand_cover c i j r hi h₁ h₂
        have hle : normalizedProfileShare x (profileShell r i) ≤
            normalizedProfileShare x (cyclicCutoffBand c r) := by
          rw [normalizedProfileShare_eq_sum, normalizedProfileShare_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ normalizedProfileBlockMass_nonneg x j
        have hlt : ¬ u ≤ normalizedProfileShare x (profileShell r i) := fun hu ↦ h (hu.trans hle)
        simp [w, thresholdShare, hlt]

/-- Halving the threshold at each doubling makes the loss logarithmic. -/
theorem profileThresholdMass_split (x : Fin n → ℝ) (r : ℕ) (u : ℝ) :
    profileThresholdMass x (profileDistant r) u ≤
      profileThresholdMass x (profileShell r) (u / 2) +
      profileThresholdMass x (profileDistant (2 * r)) (u / 2) := by
  unfold profileThresholdMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : profileDistant r i = profileShell r i ∪ profileDistant (2 * r) i := by
    ext j
    simp only [profileDistant, profileShell, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hd : Disjoint (profileShell r i) (profileDistant (2 * r) i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have h₁ := ((Finset.mem_filter.mp hj).2).2
    have h₂ := (Finset.mem_filter.mp hk).2
    omega
  have hs : normalizedProfileShare x (profileDistant r i) =
      normalizedProfileShare x (profileShell r i) + normalizedProfileShare x (profileDistant (2 * r) i) := by
    simp only [he, normalizedProfileShare_eq_sum, Finset.sum_union hd]
  have hi := normalizedProfileBlockMass_nonneg x i
  unfold thresholdShare
  split_ifs <;> linarith

end NHBandPoisson
