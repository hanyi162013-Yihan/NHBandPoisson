module

public import NHBandPoisson.BondDomination
public import NHBandPoisson.AlignedPrefactorExpansion
public import NHBandPoisson.NormalizedCycleRows

/-! The ring comparisons of Appendix C for the actual normalized amplitude moments. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

/-- Uniform share floor on a cube of radius `η` in oriented increments. -/
noncomputable def ringShareFloor (η : ℝ) : ℝ := Real.exp (-η) / (3 * Real.exp η)

theorem ringShareFloor_pos (η : ℝ) : 0 < ringShareFloor η := by
  unfold ringShareFloor
  positivity

theorem ringShareFloor_le_one {η : ℝ} (hη : 0 ≤ η) : ringShareFloor η ≤ 1 := by
  unfold ringShareFloor
  apply (div_le_one (by positivity)).mpr
  calc
    _ ≤ Real.exp η := Real.exp_le_exp.mpr (by linarith only [hη])
    _ ≤ _ := by linarith only [Real.exp_pos η]

theorem alignedRowShare_floor_on_cube (hn : 3 ≤ n + 1) (a : Fin W) (x : Fin n → ℝ)
    {η : ℝ} (hy : ∀ e, |(pinnedIncrementEquiv n x).val e| ≤ η)
    (k : Fin (n + 1)) (j : Fin 3) :
    ringShareFloor η ≤ alignedRowShare a (pinnedProfileMass x) (k, a) (cycleNeighbor k j) := by
  rw [alignedRowShare_eq_localShare hn a x k j]
  exact localShare_lower_of_abs_le (hy _) (hy _) j

theorem outwardBondShare_eq_zero_of_nonincident (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1)) (h : e ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1)))) :
    outwardBondShare k p e = 0 := by
  have hk : e ≠ k := fun h' ↦ h (by simp [h'])
  have hl : e ≠ (finRotate (n + 1)).symm k := fun h' ↦ h (by simp [h'])
  simp only [outwardBondShare, hl, hk, ite_false]

theorem normalizedAlignedBondMoment_support (hn : 3 ≤ n + 1)
    (a : Fin W) (μ : Fin (n + 1) → ℝ) (s : Finset (Site W (n + 1)))
    (z : ℂ) (k i j : Fin (n + 1))
    (h : i ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1))) ∨
      j ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1)))) :
    normalizedAlignedBondMoment a μ s z k i j = 0 := by
  rw [normalizedAlignedBondMoment_eq_bondLocalMoment hn]
  apply bondLocalMoment_apply_eq_zero
  exact h.imp (outwardBondShare_eq_zero_of_nonincident k _ i)
    (outwardBondShare_eq_zero_of_nonincident k _ j)

/-- The PSD comparison of one amplitude bond covariance with its sign average. -/
theorem normalizedAlignedBondMoment_scaled_sub_symmetrize_posSemidef
    (hn : 3 ≤ n + 1) (a : Fin W) (x : Fin n → ℝ)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {η : ℝ} (hy : ∀ e, |(pinnedIncrementEquiv n x).val e| ≤ η)
    (k e : Fin (n + 1)) :
    let A := normalizedAlignedBondMoment a (pinnedProfileMass x) s z k
    (((1 + 3 * (W : ℝ)) / ringShareFloor η ^ 2) • A - symmetrizeEdgeMoment e A).PosSemidef := by
  let μ := pinnedProfileMass x
  let p := alignedRowShare a μ (k, a)
  let c := ringShareFloor η
  let S : Finset (Fin (n + 1)) := {k, (finRotate (n + 1)).symm k}
  let t := alignedSpectralWeight a μ s k * ‖z‖ ^ 2
  have hμ := pinnedProfileMass_pos x
  have hc : 0 < c := ringShareFloor_pos η
  have hp₀ : c ≤ p k := alignedRowShare_floor_on_cube hn a x hy k (1 : Fin 3)
  have hl : c ≤ p ((finRotate (n + 1)).symm k) :=
    alignedRowShare_floor_on_cube hn a x hy k (0 : Fin 3)
  have hr : c ≤ p (finRotate (n + 1) k) := alignedRowShare_floor_on_cube hn a x hy k (2 : Fin 3)
  have hfloor (j : Fin (n + 1)) (hj : j ∈ S) : c ≤ outwardBondShare k p j := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
    by_cases hl' : j = (finRotate (n + 1)).symm k
    · simpa only [outwardBondShare, hl', ite_true] using hl
    · have hr' : j = k := hj.resolve_right hl'
      subst j
      simpa only [outwardBondShare, hl', ite_false, ite_true] using hr
  have ht₀ : 0 ≤ t := mul_nonneg (alignedSpectralWeight_nonneg a μ hμ hs k) (sq_nonneg _)
  have ht₁ : t ≤ 3 * (W : ℝ) := by
    calc
      _ ≤ alignedSpectralWeight a μ s k := mul_le_of_le_one_right
        (alignedSpectralWeight_nonneg a μ hμ hs k) (by nlinarith only [hz, norm_nonneg z])
      _ ≤ _ := alignedSpectralWeight_le_width a μ hμ hs k
  have hsum := sum_outwardBondShare_of_aligned hn a μ hμ k
  have hbound := bondLocalMoment_support_bounds (outwardBondShare k p)
    (outwardBondSign k) t (p k) c (3 * (W : ℝ)) S
    (outwardBondShare_nonneg k p (alignedRowShare_nonneg a μ hμ _)) (norm_outwardBondSign k)
    ht₀ ht₁ hc.le hp₀ hsum.le hfloor (outwardBondShare_eq_zero_of_nonincident k p)
  dsimp only
  rw [normalizedAlignedBondMoment_eq_bondLocalMoment hn]
  exact scaled_sub_symmetrizeEdgeMoment_posSemidef e _ S (sq_pos_of_pos hc) (by positivity) hbound.1 hbound.2

/-- The cost of the deleted bond is at most the fourth power of the row cost. -/
theorem determinantMoment_normalizedAlignedBond_deleted_le (hn : 3 ≤ n + 1) (a : Fin W)
    (x : Fin n → ℝ) {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {η : ℝ} (hy : ∀ e, |(pinnedIncrementEquiv n x).val e| ≤ η)
    (block : Fin n → Fin (n + 1)) (e : Fin (n + 1)) :
    let A := fun i ↦ normalizedAlignedBondMoment a (pinnedProfileMass x) s z (block i)
    (determinantMoment (deleteEdgeMoments A e)).re ≤
      ((1 + 3 * (W : ℝ)) / ringShareFloor η ^ 2) ^ 4 *
        (determinantMoment (transformEdgeMoments A (cycleIncidenceMatrix ℂ n))).re := by
  let μ := pinnedProfileMass x
  let C := (1 + 3 * (W : ℝ)) / ringShareFloor η ^ 2
  have hη : 0 ≤ η := (abs_nonneg _).trans (hy 0)
  have hf := ringShareFloor_le_one hη
  have hf₀ := (ringShareFloor_pos η).le
  have hC : 1 ≤ C := by
    apply (one_le_div (sq_pos_of_pos (ringShareFloor_pos η))).mpr
    nlinarith only [hf, hf₀, (by positivity : 0 ≤ (W : ℝ))]
  exact determinantMoment_deletedEdge_le_sparse_cycle _ (fun i ↦
    normalizedAlignedBondMoment_posSemidef hn a μ (pinnedProfileMass_pos x) hs z (block i))
    block e C hC (fun i ↦ normalizedAlignedBondMoment_support hn a μ s z (block i))
    (fun i _ ↦ normalizedAlignedBondMoment_scaled_sub_symmetrize_posSemidef hn a x hs z hz hy (block i) e)

end NHBandPoisson
