module

public import NHBandPoisson.CyclicCutoff

/-! Weighted counting of ordered pairs at one cyclic distance scale. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- Sum over a family of finite sets by first counting how many contain
each element. -/
theorem sum_over_cover_eq_weighted_counts {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (S : A → Finset B) (w : B → ℝ) :
    (∑ a, ∑ b ∈ S a, w b) = ∑ b, ((Finset.univ.filter (fun a ↦ b ∈ S a)).card : ℝ) * w b := by
  classical
  have h (a : A) : (∑ b ∈ S a, w b) = ∑ b : B, if b ∈ S a then w b else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

variable {n : ℕ}

/-- The normalized mass on a single block of the pinned log profile. -/
noncomputable def normalizedProfileBlockMass (x : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  pinnedProfileMass x i / ∑ j, pinnedProfileMass x j

theorem normalizedProfileBlockMass_nonneg (x : Fin n → ℝ) (i : Fin (n + 1)) :
    0 ≤ normalizedProfileBlockMass x i :=
  div_nonneg (pinnedProfileMass_pos x i).le
    (Finset.sum_nonneg fun j _ ↦ (pinnedProfileMass_pos x j).le)

theorem sum_normalizedProfileBlockMass (x : Fin n → ℝ) : ∑ i, normalizedProfileBlockMass x i = 1 := by
  unfold normalizedProfileBlockMass
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun i _ ↦ pinnedProfileMass_pos x i) Finset.univ_nonempty).ne']

theorem normalizedProfileShare_eq_sum (x : Fin n → ℝ) (S : Finset (Fin (n + 1))) :
    normalizedProfileShare x S = ∑ i ∈ S, normalizedProfileBlockMass x i := by
  unfold normalizedProfileShare normalizedProfileBlockMass
  rw [Finset.sum_div]

theorem continuous_normalizedProfileBlockMass (i : Fin (n + 1)) :
    Continuous (fun x : Fin n → ℝ ↦ normalizedProfileBlockMass x i) := by
  simpa only [normalizedProfileShare_eq_sum, Finset.sum_singleton] using
    continuous_normalizedProfileShare ({i} : Finset (Fin (n + 1)))

/-- The product mass of an ordered pair. -/
noncomputable def profilePairWeight (x : Fin n → ℝ) (p : Fin (n + 1) × Fin (n + 1)) :=
  normalizedProfileBlockMass x p.1 * normalizedProfileBlockMass x p.2

theorem profilePairWeight_nonneg (x : Fin n → ℝ) (p : Fin (n + 1) × Fin (n + 1)) :
    0 ≤ profilePairWeight x p :=
  mul_nonneg (normalizedProfileBlockMass_nonneg x p.1) (normalizedProfileBlockMass_nonneg x p.2)

theorem continuous_profilePairWeight (p : Fin (n + 1) × Fin (n + 1)) :
    Continuous (fun x : Fin n → ℝ ↦ profilePairWeight x p) :=
  (continuous_normalizedProfileBlockMass p.1).mul (continuous_normalizedProfileBlockMass p.2)

theorem normalizedProfileShare_mul_eq_pairs (x : Fin n → ℝ) (A B : Finset (Fin (n + 1))) :
    normalizedProfileShare x A * normalizedProfileShare x B =
      ∑ p ∈ A ×ˢ B, profilePairWeight x p := by
  rw [Finset.sum_product, normalizedProfileShare_eq_sum, normalizedProfileShare_eq_sum, Finset.sum_mul]
  simp only [profilePairWeight, Finset.mul_sum]

/-- Ordered pairs whose distances are at least `4r` and below `8r`. -/
def profileAnnulusPairs (n r : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter (fun p ↦ 4 * r ≤ cyclicBlockDistance p.1 p.2 ∧ cyclicBlockDistance p.1 p.2 < 8 * r)

/-- Product mass in the annulus at one scale. -/
noncomputable def profileAnnulusMass (x : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ p ∈ profileAnnulusPairs n r, profilePairWeight x p

theorem profileAnnulusMass_nonneg (x : Fin n → ℝ) (r : ℕ) : 0 ≤ profileAnnulusMass x r :=
  Finset.sum_nonneg fun p _ ↦ profilePairWeight_nonneg x p

theorem continuous_profileAnnulusMass (n r : ℕ) :
    Continuous (fun x : Fin n → ℝ ↦ profileAnnulusMass x r) :=
  continuous_finsetSum _ fun p _ ↦ continuous_profilePairWeight p

/-- Each annulus pair is covered at least `r+1` times by the ball-band pairs. -/
theorem profileAnnulusMass_mul_le_sum_splits (x : Fin n → ℝ) {r : ℕ} (hr : r < n + 1) :
    (r + 1 : ℝ) * profileAnnulusMass x r ≤
      ∑ c : Fin (n + 1), normalizedProfileShare x (cyclicBlockBall c r) *
        normalizedProfileShare x (cyclicCutoffBand c r) := by
  let S (c : Fin (n + 1)) := cyclicBlockBall c r ×ˢ cyclicCutoffBand c r
  let T (p : Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter (fun c ↦ p ∈ S c)
  have hc (p : Fin (n + 1) × Fin (n + 1)) (hp : p ∈ profileAnnulusPairs n r) :
      r + 1 ≤ (T p).card := by
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hp).2
    have hsub : cyclicBlockBall p.1 r ⊆ T p := by
      intro c hi
      have hc : p.1 ∈ cyclicBlockBall c r := by
        rw [mem_cyclicBlockBall, cyclicBlockDistance_comm, ← mem_cyclicBlockBall]
        exact hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨hc, cyclicCutoffBand_cover c p.1 p.2 r hc h₁ h₂⟩⟩
    exact (card_cyclicBlockBall_ge p.1 hr).trans (Finset.card_le_card hsub)
  simp_rw [normalizedProfileShare_mul_eq_pairs]
  change (r + 1 : ℝ) * profileAnnulusMass x r ≤ ∑ c, ∑ p ∈ S c, profilePairWeight x p
  rw [sum_over_cover_eq_weighted_counts]
  unfold profileAnnulusMass
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ profileAnnulusPairs n r, ((T p).card : ℝ) * profilePairWeight x p := by
      exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hc p hp)
        (profilePairWeight_nonneg x p)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦
      mul_nonneg (by positivity) (profilePairWeight_nonneg x p)

/-- The support balls have uniformly bounded multiplicity. -/
theorem sum_support_profileShare_le (x : Fin n → ℝ) (r : ℕ) :
    (∑ c : Fin (n + 1), normalizedProfileShare x (cyclicBlockBall c (12 * r))) ≤
      24 * (r : ℝ) + 1 := by
  simp_rw [normalizedProfileShare_eq_sum]
  rw [sum_over_cover_eq_weighted_counts (fun c ↦ cyclicBlockBall c (12 * r))]
  have hs (i : Fin (n + 1)) : (Finset.univ.filter (fun c ↦ i ∈ cyclicBlockBall c (12 * r))) =
      cyclicBlockBall i (12 * r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cyclicBlockBall]
    rw [cyclicBlockDistance_comm]
  simp_rw [hs]
  calc
    _ ≤ ∑ i, (24 * (r : ℝ) + 1) * normalizedProfileBlockMass x i := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (normalizedProfileBlockMass_nonneg x i)
      have h : (cyclicBlockBall i (12 * r)).card ≤ 24 * r + 1 := by
        have h := card_cyclicBlockBall_le i (12 * r)
        omega
      exact_mod_cast h
    _ = _ := by rw [← Finset.mul_sum, sum_normalizedProfileBlockMass, mul_one]

end NHBandPoisson
