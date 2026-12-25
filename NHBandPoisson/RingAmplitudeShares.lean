module

public import NHBandPoisson.AlignedAmplitudeForm
public import NHBandPoisson.ReferencePrefactorSlopes

/-! The actual three neighborhood shares in ring increment coordinates. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- Previous, current, and next site in a cycle neighborhood. -/
def cycleNeighbor {ℓ : ℕ} (k : Fin ℓ) (j : Fin 3) : Fin ℓ :=
  if j = 0 then (finRotate ℓ).symm k else if j = 1 then k else finRotate ℓ k

theorem sum_if_adjacent_eq_neighbors {ℓ : ℕ} {A : Type*} [AddCommMonoid A]
    (hℓ : 3 ≤ ℓ) (k : Fin ℓ) (f : Fin ℓ → A) :
    (∑ j, if Adjacent k j then f j else 0) = ∑ i : Fin 3, f (cycleNeighbor k i) := by
  let : NeZero ℓ := ⟨by omega⟩
  let l := (finRotate ℓ).symm k
  let r := finRotate ℓ k
  have hlr : l ≠ r := finRotate_prev_ne_next hℓ k
  have hrk : r ≠ k := finRotate_ne_self hℓ k
  have hlk : l ≠ k := by
    intro h
    exact hrk (by simpa only [l, Equiv.apply_symm_apply] using (congrArg (finRotate ℓ) h).symm)
  have h (j : Fin ℓ) : (if Adjacent k j then f j else 0) =
      (if j = l then f j else 0) + (if j = k then f j else 0) + (if j = r then f j else 0) := by
    simp only [adjacent_iff_rotate]
    change (if j = l ∨ j = k ∨ j = r then f j else 0) = _
    by_cases h₁ : j = l
    · subst j
      simp only [hlk, hlr, ite_false, ite_true, true_or, add_zero]
    · by_cases h₂ : j = k
      · subst j
        simp only [Ne.symm hlk, Ne.symm hrk, ite_false, ite_true, true_or, or_true,
          zero_add, add_zero]
      · by_cases h₃ : j = r
        · subst j
          simp only [Ne.symm hlr, hrk, ite_false, ite_true, or_true, zero_add]
        · simp only [h₁, h₂, h₃, or_self, ite_false, add_zero]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_three]
  simp [cycleNeighbor, l, r, add_assoc]

theorem cycleNeighbor_adjacent {ℓ : ℕ} [NeZero ℓ] (k : Fin ℓ) (j : Fin 3) :
    Adjacent k (cycleNeighbor k j) := by
  rw [adjacent_iff_rotate]
  by_cases h₀ : j = 0
  · simp only [cycleNeighbor, h₀, ite_true, true_or]
  · by_cases h₁ : j = 1
    · rw [cycleNeighbor, ite_eq_right h₀, ite_eq_left h₁]
      exact Or.inr (Or.inl rfl)
    · simp only [cycleNeighbor, h₀, h₁, ite_false, or_true]

theorem pinnedProfileMass_eq_exp {n : ℕ} (x : Fin n → ℝ) (j : Fin (n + 1)) :
    pinnedProfileMass x j = Real.exp (pinnedRealProfile x j) := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [pinnedProfileMass, pinnedRealProfile]
  · rfl

theorem pinnedProfileMass_eq_neighbor_numerator {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1))
    (j : Fin 3) :
    let y := (pinnedIncrementEquiv n x).val
    pinnedProfileMass x (cycleNeighbor k j) =
      pinnedProfileMass x k * shareNumerator (y ((finRotate (n + 1)).symm k)) (y k) j := by
  dsimp only
  by_cases h₀ : j = 0
  · simp only [cycleNeighbor, shareNumerator, h₀, ite_true, pinnedProfileMass_eq_exp,
      pinnedIncrementEquiv_val, logMassIncrements, Equiv.apply_symm_apply, ← Real.exp_add]
    congr 1
    ring
  · by_cases h₁ : j = 1
    · rw [cycleNeighbor, ite_eq_right h₀, ite_eq_left h₁, shareNumerator, ite_eq_right h₀,
        ite_eq_left h₁, mul_one]
    · simp only [cycleNeighbor, shareNumerator, h₀, h₁, ite_false, pinnedProfileMass_eq_exp,
        pinnedIncrementEquiv_val, logMassIncrements, ← Real.exp_add]
      congr 1
      ring

/-- Substitute the two oriented increments into the actual tilted row shares. -/
theorem alignedRowShare_eq_localShare {W n : ℕ} (hn : 3 ≤ n + 1) (a : Fin W)
    (x : Fin n → ℝ) (k : Fin (n + 1)) (j : Fin 3) :
    let y := (pinnedIncrementEquiv n x).val
    alignedRowShare a (pinnedProfileMass x) (k, a) (cycleNeighbor k j) =
      localShare (y ((finRotate (n + 1)).symm k)) (y k) j := by
  let μ := pinnedProfileMass x
  let y := (pinnedIncrementEquiv n x).val
  have hμ (k : Fin (n + 1)) : 0 < μ k := by
    rw [show μ k = _ from pinnedProfileMass_eq_exp x k]
    exact Real.exp_pos _
  have hS : alignedRowMass a μ (k, a) =
      μ k * ∑ i : Fin 3, shareNumerator (y ((finRotate (n + 1)).symm k)) (y k) i := by
    rw [alignedRowMass_eq_supportedMass a μ (fun i ↦ (hμ i).le), sum_if_adjacent_eq_neighbors hn]
    simp_rw [show ∀ i, μ (cycleNeighbor k i) =
      μ k * shareNumerator (y ((finRotate (n + 1)).symm k)) (y k) i from
        pinnedProfileMass_eq_neighbor_numerator x k, ← Finset.mul_sum]
  dsimp only
  change alignedRowShare a μ (k, a) (cycleNeighbor k j) = _
  rw [alignedRowShare, ite_eq_left (cycleNeighbor_adjacent k j), hS,
    show μ (cycleNeighbor k j) = _ from pinnedProfileMass_eq_neighbor_numerator x k j]
  exact mul_div_mul_left _ _ (hμ k).ne'

/-- A uniform positive lower bound on all the shares on a fixed increment cube. -/
theorem localShare_lower_of_abs_le {η u v : ℝ} (hu : |u| ≤ η) (hv : |v| ≤ η) (j : Fin 3) :
    Real.exp (-η) / (3 * Real.exp η) ≤ localShare u v j := by
  have hη : 0 ≤ η := (abs_nonneg _).trans hu
  have hN (i : Fin 3) : Real.exp (-η) ≤ shareNumerator u v i ∧ shareNumerator u v i ≤ Real.exp η := by
    have h₁ : Real.exp (-η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [hη])
    have h₂ : 1 ≤ Real.exp η := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hη
    unfold shareNumerator
    split_ifs
    · exact ⟨Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans hu)),
        Real.exp_le_exp.mpr ((neg_le_abs _).trans hu)⟩
    · exact ⟨h₁, h₂⟩
    · exact ⟨Real.exp_le_exp.mpr (neg_le.mp ((neg_le_abs _).trans hv)),
        Real.exp_le_exp.mpr ((le_abs_self _).trans hv)⟩
  let S := ∑ i : Fin 3, shareNumerator u v i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ shareNumerator_pos _ _ i) Finset.univ_nonempty
  have hS' : S ≤ 3 * Real.exp η := by
    calc
      _ ≤ ∑ _i : Fin 3, Real.exp η := Finset.sum_le_sum fun i _ ↦ (hN i).2
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ Real.exp (-η) / S := div_le_div_of_nonneg_left (Real.exp_pos _).le hS hS'
    _ ≤ _ := div_le_div_of_nonneg_right (hN j).1 hS.le

end NHBandPoisson
