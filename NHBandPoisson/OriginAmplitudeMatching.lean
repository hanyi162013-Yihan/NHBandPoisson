module

public import NHBandPoisson.ReferenceBondMass
public import NHBandPoisson.OriginAmplitudeSlope

/-! Feasible row assignments bound the cumulative change of the origin
Jacobian terms, independently of the number of rows. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {n W : ℕ}

theorem exists_deletedBondMatching_of_amplitudeMoment_pos (hn : 3 ≤ n + 1)
    (a : Fin W) (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (b : Fin (n + 1) → Fin (n + 1))
    (h : 0 < (determinantMoment (fun i ↦ normalizedAlignedAmplitudeMoment 0 a z μ s (b i))).re) :
    ∃ (r e : Fin (n + 1)) (σ : Equiv.Perm (Fin n)), DeletedBondMatching (b ∘ r.succAbove) e σ := by
  by_contra! hbad
  have hzref : alignedCycleAmplitudeReference a μ s z b = 0 := by
    unfold alignedCycleAmplitudeReference cycleAmplitudeReference
    apply Finset.sum_eq_zero
    intro r _
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ ↦ ?_)
    exact congrArg Complex.re (determinantMoment_deletedBond_eq_zero_of_no_matching
      (normalizedAlignedBondMoment a μ s z) (b ∘ r.succAbove) e
      (normalizedAlignedBondMoment_support hn a μ s z) (fun ⟨σ, hσ⟩ ↦ hbad r e σ hσ))
  have hle := determinantMoment_le_alignedCycleAmplitudeReference hn a μ hμ hs z hz b
  rw [hzref, mul_zero] at hle
  exact h.not_ge hle

/-- The retained rows in a matching can use each neighborhood at most twice,
since the two distinct incident edges are their only possible assignments. -/
theorem sum_weight_le_of_deletedBondMatching
    (b : Fin (n + 1) → Fin (n + 1)) (r e : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (hσ : DeletedBondMatching (b ∘ r.succAbove) e σ)
    (w : Fin (n + 1) → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, w (b i)) ≤ 3 * ∑ j, w j := by
  let q (j : Fin (n + 1)) := w j + w (finRotate (n + 1) j)
  have hq (j : Fin (n + 1)) : 0 ≤ q j := add_nonneg (hw _) (hw _)
  have hrows : (∑ i : Fin n, w (b (r.succAbove i))) ≤ ∑ j, q j := by
    calc
      _ ≤ ∑ i, q (e.succAbove (σ i)) := by
        apply Finset.sum_le_sum
        intro i _
        obtain hi | hi := hσ i
        · rw [show b (r.succAbove i) = _ from hi]
          exact le_add_of_nonneg_right (hw _)
        · rw [show b (r.succAbove i) = _ from hi]
          exact le_add_of_nonneg_left (hw _)
      _ = ∑ i, q (e.succAbove i) := Equiv.sum_comp σ (q ∘ e.succAbove)
      _ ≤ _ := by rw [e.sum_univ_succAbove q]; exact le_add_of_nonneg_left (hq e)
  have hqsum : (∑ j, q j) = 2 * ∑ j, w j := by
    simp only [q, Finset.sum_add_distrib, Equiv.sum_comp (finRotate (n + 1)) w, two_mul]
  have hsingle : w (b r) ≤ ∑ j, w j :=
    Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ (b r))
  change (∑ i, (w ∘ b) i) ≤ _
  rw [r.sum_univ_succAbove (w ∘ b)]
  change w (b r) + (∑ i : Fin n, w (b (r.succAbove i))) ≤ _
  linarith only [hrows, hsingle, hqsum]

/-- Logarithm of the residual monomial of site masses for an amplitude row selection. -/
noncomputable def amplitudeMassLog (x : Fin n → ℝ) (b : Fin (n + 1) → Fin (n + 1)) : ℝ :=
  (∑ i, pinnedRealProfile x (b i)) - ∑ j, pinnedRealProfile x j

theorem exp_amplitudeMassLog (x : Fin n → ℝ) (b : Fin (n + 1) → Fin (n + 1)) :
    Real.exp (amplitudeMassLog x b) = (∏ i, pinnedProfileMass x (b i)) / ∏ j, pinnedProfileMass x j := by
  simp only [amplitudeMassLog, Real.exp_sub, Real.exp_sum, pinnedProfileMass_eq_exp]

/-- After removing the spectral row and one edge, the monomial uses each
remaining oriented increment at most once. -/
theorem amplitudeMassLog_sub_le_of_deletedBondMatching
    (x x' : Fin n → ℝ) (b : Fin (n + 1) → Fin (n + 1)) (r e : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (hσ : DeletedBondMatching (b ∘ r.succAbove) e σ) :
    amplitudeMassLog x b - amplitudeMassLog x' b ≤
      2 * ∑ i, |(pinnedIncrementEquiv n x).val i - (pinnedIncrementEquiv n x').val i| := by
  let y := pinnedIncrementEquiv n x
  let y' := pinnedIncrementEquiv n x'
  let d (i : Fin (n + 1)) := |y.val i - y'.val i|
  let P (j : Fin (n + 1)) := pinnedRealProfile x j - pinnedRealProfile x' j
  have hsplit : amplitudeMassLog x b - amplitudeMassLog x' b =
      P (b r) - P e +
        ∑ i : Fin n, (P (b (r.succAbove i)) - P (e.succAbove (σ i))) := by
    have heq : (∑ i, P (e.succAbove (σ i))) = ∑ i, P (e.succAbove i) :=
      Equiv.sum_comp σ (P ∘ e.succAbove)
    rw [Finset.sum_sub_distrib, heq]
    have hb := r.sum_univ_succAbove (P ∘ b)
    have he := e.sum_univ_succAbove P
    simp only [Function.comp_apply] at hb
    simp only [amplitudeMassLog, P, Finset.sum_sub_distrib] at hb he ⊢
    linarith only [hb, he]
  have hpin : P (b r) - P e ≤ ∑ i, d i := by
    have h := (le_abs_self _).trans (abs_ringLogMassDiff_sub_le y y' (b r) e)
    simp only [y, y', ringLogMassDiff_pinnedIncrementEquiv] at h
    dsimp only [P, d, y, y']
    linarith only [h]
  have hrows : (∑ i : Fin n, (P (b (r.succAbove i)) - P (e.succAbove (σ i)))) ≤ ∑ i, d i := by
    calc
      _ ≤ ∑ i, d (e.succAbove (σ i)) := by
        apply Finset.sum_le_sum
        intro i _
        obtain hi | hi := hσ i
        · rw [show b (r.succAbove i) = _ from hi, sub_self]
          exact abs_nonneg _
        · rw [show b (r.succAbove i) = _ from hi]
          let j := e.succAbove (σ i)
          have h : P (finRotate (n + 1) j) - P j = y.val j - y'.val j := by
            simp only [P, y, y', pinnedIncrementEquiv_val, logMassIncrements]
            ring
          change P (finRotate (n + 1) j) - P j ≤ d j
          rw [h]
          exact le_abs_self _
      _ = ∑ i, d (e.succAbove i) := Equiv.sum_comp σ (d ∘ e.succAbove)
      _ ≤ _ := by rw [e.sum_univ_succAbove d]; exact le_add_of_nonneg_left (abs_nonneg _)
  rw [hsplit]
  exact add_le_add hpin hrows |>.trans_eq (by ring)

end NHBandPoisson
