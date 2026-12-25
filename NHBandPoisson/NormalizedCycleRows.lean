module

public import NHBandPoisson.AmplitudeBondForm
public import NHBandPoisson.BondCovariance
public import NHBandPoisson.RingAmplitudeShares

/-! Substitute the actual normalized row moments into the cycle comparison. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

/-- The spectral variance of a normalized amplitude row. -/
noncomputable def alignedSpectralWeight (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (s : Finset (Site W (n + 1))) (k : Fin (n + 1)) : ℝ :=
  alignedAmplitudeMultiplier s k * alignedRowShare a μ (k, a) k

/-- The actual normalized moment in the oriented bond coordinates. -/
noncomputable def normalizedAlignedBondMoment (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (s : Finset (Site W (n + 1))) (z : ℂ) (k : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  amplitudeBondMoment k (alignedRowShare a μ (k, a)) (alignedSpectralWeight a μ s k) z

theorem alignedSpectralWeight_nonneg (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ k, 0 < μ k) {s : Finset (Site W (n + 1))}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin (n + 1)) :
    0 ≤ alignedSpectralWeight a μ s k := by
  unfold alignedSpectralWeight
  exact mul_nonneg (by linarith only [three_le_alignedAmplitudeMultiplier a hs k])
    (alignedRowShare_nonneg a μ hμ _ _)

theorem alignedSpectralWeight_le_width (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ k, 0 < μ k) {s : Finset (Site W (n + 1))}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin (n + 1)) :
    alignedSpectralWeight a μ s k ≤ 3 * (W : ℝ) := by
  let p := alignedRowShare a μ (k, a)
  have hp := alignedRowShare_nonneg a μ hμ (k, a)
  have hpk : p k ≤ 1 := by
    have h := Finset.single_le_sum (f := p) (fun i _ ↦ hp i) (Finset.mem_univ k)
    simpa only [p, sum_alignedRowShare a μ hμ (k, a)] using h
  have hrows : (1 : ℝ) ≤ (survivingBlockRows s k).card := by
    exact_mod_cast survivingBlockRows_card_pos a hs k
  have hν : alignedAmplitudeMultiplier s k ≤ 3 * (W : ℝ) :=
    div_le_self (by positivity) hrows
  calc
    _ ≤ alignedAmplitudeMultiplier s k := mul_le_of_le_one_right
      (by linarith only [three_le_alignedAmplitudeMultiplier a hs k]) hpk
    _ ≤ _ := hν

theorem alignedRowShare_eq_zero_of_nonadjacent (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (k j : Fin (n + 1)) (h : ¬ Adjacent k j) :
    alignedRowShare a μ (k, a) j = 0 := by simp [alignedRowShare, h]

theorem sum_outwardBondShare (hn : 3 ≤ n + 1) (p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ e, outwardBondShare k p e = p ((finRotate (n + 1)).symm k) + p (finRotate (n + 1) k) := by
  let l := (finRotate (n + 1)).symm k
  have hlk : l ≠ k := by
    intro h
    exact finRotate_ne_self hn k (by simpa only [l, Equiv.apply_symm_apply] using
      (congrArg (finRotate (n + 1)) h).symm)
  have h (e : Fin (n + 1)) :
      outwardBondShare k p e = (if e = l then p l else 0) + (if e = k then p (finRotate (n + 1) k) else 0) := by
    change (if e = l then p l else if e = k then p (finRotate (n + 1) k) else 0) = _
    by_cases he : e = l
    · subst e
      simp only [hlk, ite_true, ite_false, add_zero]
    · simp only [he, ite_false, zero_add]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem sum_alignedRowShare_neighbors (hn : 3 ≤ n + 1) (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ k, 0 < μ k) (k : Fin (n + 1)) :
    ∑ j : Fin 3, alignedRowShare a μ (k, a) (cycleNeighbor k j) = 1 := by
  rw [← sum_if_adjacent_eq_neighbors hn]
  have h (j : Fin (n + 1)) : (if Adjacent k j then alignedRowShare a μ (k, a) j else 0) =
      alignedRowShare a μ (k, a) j := by
    by_cases hj : Adjacent k j <;> simp [hj, alignedRowShare_eq_zero_of_nonadjacent a μ k j]
  simp only [h, sum_alignedRowShare a μ hμ (k, a)]

theorem sum_outwardBondShare_of_aligned (hn : 3 ≤ n + 1) (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ k, 0 < μ k) (k : Fin (n + 1)) :
    (∑ e, outwardBondShare k (alignedRowShare a μ (k, a)) e) = 1 - alignedRowShare a μ (k, a) k := by
  rw [sum_outwardBondShare hn]
  have h := sum_alignedRowShare_neighbors hn a μ hμ k
  rw [Fin.sum_univ_three] at h
  change alignedRowShare a μ (k, a) ((finRotate (n + 1)).symm k) + alignedRowShare a μ (k, a) k +
    alignedRowShare a μ (k, a) (finRotate (n + 1) k) = 1 at h
  linarith only [h]

theorem norm_outwardBondSign (k j : Fin (n + 1)) : ‖outwardBondSign k j‖ = 1 := by
  unfold outwardBondSign
  split_ifs <;> simp

theorem outwardBondShare_nonneg (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ) (hp : ∀ j, 0 ≤ p j)
    (e : Fin (n + 1)) : 0 ≤ outwardBondShare k p e := by
  unfold outwardBondShare
  split_ifs <;> first | exact hp _ | exact le_rfl

theorem normalizedAlignedBondMoment_eq_bondLocalMoment (hn : 3 ≤ n + 1) (a : Fin W)
    (μ : Fin (n + 1) → ℝ) (s : Finset (Site W (n + 1))) (z : ℂ) (k : Fin (n + 1)) :
    normalizedAlignedBondMoment a μ s z k =
      bondLocalMoment (outwardBondShare k (alignedRowShare a μ (k, a))) (outwardBondSign k)
        (alignedSpectralWeight a μ s k * ‖z‖ ^ 2) :=
  amplitudeBondMoment_eq_diagonal_add_rankOne _ _ _ _ hn

theorem normalizedAlignedBondMoment_posSemidef (hn : 3 ≤ n + 1) (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ j, 0 < μ j) {s : Finset (Site W (n + 1))}
    (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ) (k : Fin (n + 1)) :
    (normalizedAlignedBondMoment a μ s z k).PosSemidef := by
  rw [normalizedAlignedBondMoment_eq_bondLocalMoment hn]
  apply bondLocalMoment_posSemidef _ _ _ (outwardBondShare_nonneg k _ (alignedRowShare_nonneg a μ hμ _))
    (norm_outwardBondSign k) (mul_nonneg (alignedSpectralWeight_nonneg a μ hμ hs k) (sq_nonneg _))
  rw [sum_outwardBondShare_of_aligned hn a μ hμ]
  exact sub_le_self _ (alignedRowShare_nonneg a μ hμ _ _)

/-- The normalized amplitude moment away from the pin equals the actual bond
covariance pulled back along the pinned incidence matrix. -/
theorem normalizedAlignedAmplitudeMoment_submatrix_eq_bonds
    (hn : 3 ≤ n + 1) (a : Fin W) (z : ℂ) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ j, 0 < μ j) (s : Finset (Site W (n + 1))) (k : Fin (n + 1)) :
    (normalizedAlignedAmplitudeMoment 0 a z μ s k).submatrix Fin.succ Fin.succ =
      (cycleIncidenceMatrix ℂ n)ᵀ * normalizedAlignedBondMoment a μ s z k *
        ((cycleIncidenceMatrix ℂ n)ᵀ)ᴴ := by
  apply amplitudeSiteMoment_minor_eq_bond hn k _ (sum_alignedRowShare a μ hμ (k, a))
  intro j hj
  exact (adjacent_iff_rotate k j).mp (by
    by_contra! h
    exact hj (alignedRowShare_eq_zero_of_nonadjacent a μ k j h))

end NHBandPoisson
