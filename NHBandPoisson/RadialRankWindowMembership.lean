module

public import NHBandPoisson.PoissonRadialReadoutFromMatching
public import NHBandPoisson.PoissonOrderedArrivalLaw

/-! A rational radial shell isolates any strictly ordered Poisson rank.
Agreement of counts in the shell and its Borel subsets then gives
exact agreement of membership for that rank. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped Classical Topology ENNReal

namespace NHBandPoisson

def rationalRadialShell (r : ℚ × ℚ) : Set ℂ := {w | (r.1 : ℝ) < ‖w‖ ∧ ‖w‖ < (r.2 : ℝ)}

theorem isOpen_rationalRadialShell (r : ℚ × ℚ) : IsOpen (rationalRadialShell r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isBounded_rationalRadialShell (r : ℚ × ℚ) : Bornology.IsBounded (rationalRadialShell r) :=
  isBounded_ball.subset fun w hw ↦ mem_ball_zero_iff.mpr hw.2

theorem exists_rationalRadialShell_isolating_rank {x : ℕ → ℂ}
    (h : StrictMono (fun q ↦ ‖x q‖)) (q : ℕ) :
    ∃ r : ℚ × ℚ, ∀ k, x k ∈ rationalRadialShell r ↔ k = q := by
  obtain ⟨b, hqb, hb⟩ := exists_rat_btwn (h (Nat.lt_succ_self q))
  have hUpper {k : ℕ} (hk : ‖x k‖ < (b : ℝ)) : k ≤ q := by
    by_contra! hne
    exact (hb.le.trans (h.monotone (Nat.succ_le_of_lt hne))).not_gt hk
  cases q with
  | zero =>
      refine ⟨(-1, b), fun k ↦ ⟨fun hk ↦ Nat.le_zero.mp (hUpper hk.2), ?_⟩⟩
      intro hk
      subst k
      exact ⟨by exact_mod_cast (by linarith [norm_nonneg (x 0)] : (-1 : ℝ) < ‖x 0‖), hqb⟩
  | succ q =>
      obtain ⟨a, hqa, ha⟩ := exists_rat_btwn (h (Nat.lt_succ_self q))
      refine ⟨(a, b), fun k ↦ ⟨?_, fun hk ↦ hk.symm ▸ ⟨ha, hqb⟩⟩⟩
      intro hk
      refine le_antisymm (hUpper hk.2) (Nat.succ_le_of_lt ?_)
      by_contra! hle
      exact ((h.monotone hle).trans hqa.le).not_gt hk.1

theorem finitePointWindowCount_inter_of_count_one
    {I : Type*} [Fintype I] (x : I → ℂ) {D B : Set ℂ} (i : I) (hi : x i ∈ D)
    (hD : finitePointWindowCount x D = 1) :
    finitePointWindowCount x (D ∩ B) = if x i ∈ B then 1 else 0 := by
  classical
  unfold finitePointWindowCount at hD ⊢
  let F := Finset.univ.filter (fun j ↦ x j ∈ D)
  have hF : F.card = 1 := hD
  obtain ⟨j, hJ⟩ := Finset.card_eq_one.mp hF
  have hI : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hij : i = j := Finset.mem_singleton.mp (hJ ▸ hI)
  subst j
  have hDj (j : I) : x j ∈ D ↔ j = i := by
    have hMem : j ∈ F ↔ x j ∈ D := by simp [F]
    rw [hJ, Finset.mem_singleton] at hMem
    exact hMem.symm
  calc
    _ = (({i} : Finset I).filter (fun j ↦ x j ∈ B)).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff, Finset.mem_singleton, hDj]
    _ = _ := by
      rw [Finset.filter_singleton]
      by_cases h : x i ∈ B <;> simp [h]

theorem exists_finiteRankedReadout_eq_point_of_lt_card
    {I : Type*} [Fintype I] [LinearOrder I] (x : I → ℂ) {q : ℕ} (hq : q < Fintype.card I) :
    ∃ j, finiteRankedReadout (fun i ↦ ‖x i‖) x 0 q = x j := by
  let key (j : I) := toLex (‖x j‖, j)
  have hKey : Injective key := fun _ _ he ↦ congrArg (fun k ↦ (ofLex k).2) he
  obtain ⟨j, hj⟩ := exists_finiteStrictRank_eq key hKey hq
  exact ⟨j, finiteRankedReadout_eq x 0 hj⟩

namespace PlanarPoissonSample

theorem borelWindowCount_inter_of_isolating_rank
    (x : State) (hAtoms : atoms x = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint x j)))
    {D B : Set ℂ} (hD : MeasurableSet D) (hB : MeasurableSet B) {q : ℕ}
    (hIso : ∀ j, radialSpectralPoint x j ∈ D ↔ j = q) :
    borelWindowCount (D ∩ B) x = if radialSpectralPoint x q ∈ B then 1 else 0 := by
  have hTerm (j : ℕ) (hj : j ≠ q) :
      Measure.dirac (radialSpectralPoint x j) (D ∩ B) = 0 := by
    rw [Measure.dirac_apply' _ (hD.inter hB)]
    exact indicator_of_notMem (fun h ↦ hj ((hIso j).mp h.1)) _
  unfold borelWindowCount
  rw [hAtoms, Measure.sum_apply _ (hD.inter hB), tsum_eq_single q hTerm, Measure.dirac_apply' _ (hD.inter hB)]
  have hMem := (hIso q).mpr rfl
  by_cases h : radialSpectralPoint x q ∈ B <;> simp [hMem, h]

theorem eventually_rankedReadout_mem_iff_of_compatible_shellCounts
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, LinearOrder (I n)]
    (x : ∀ n, I n → ℂ) (p : State)
    (hDim : Tendsto (fun n ↦ Fintype.card (I n)) atTop atTop)
    (hOrder : StrictMono (fun q ↦ ‖radialSpectralPoint p q‖))
    (hAtoms : atoms p = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint p j)))
    (hRank : Tendsto (fun n ↦ finiteRankedReadout (fun i ↦ ‖x n i‖) (x n) 0)
      atTop (𝓝 (radialSpectralPoint p)))
    {B : Set ℂ} (hB : MeasurableSet B)
    (hShell : ∀ r : ℚ × ℚ, ∀ᶠ n in atTop,
      finitePointWindowCount (x n) (rationalRadialShell r) = borelWindowCount (rationalRadialShell r) p)
    (hSub : ∀ r : ℚ × ℚ, ∀ᶠ n in atTop,
      finitePointWindowCount (x n) (rationalRadialShell r ∩ B) = borelWindowCount (rationalRadialShell r ∩ B) p)
    (q : ℕ) :
    ∀ᶠ n in atTop, finiteRankedReadout (fun i ↦ ‖x n i‖) (x n) 0 q ∈ B ↔ radialSpectralPoint p q ∈ B := by
  obtain ⟨r, hIso⟩ := exists_rationalRadialShell_isolating_rank hOrder q
  let D := rationalRadialShell r
  have hD : IsOpen D := isOpen_rationalRadialShell r
  have hIn : radialSpectralPoint p q ∈ D := (hIso q).mpr rfl
  have hOne := borelWindowCount_inter_of_isolating_rank p hAtoms hD.measurableSet MeasurableSet.univ hIso
  rw [inter_univ] at hOne
  simp only [mem_univ, ite_true] at hOne
  have hModel := borelWindowCount_inter_of_isolating_rank p hAtoms hD.measurableSet hB hIso
  filter_upwards [hShell r, hSub r, hDim.eventually_gt_atTop q,
    (tendsto_pi_nhds.mp hRank q).eventually (hD.mem_nhds hIn)] with n hS hSB hSize hInN
  obtain ⟨i, hi⟩ := exists_finiteRankedReadout_eq_point_of_lt_card (x n) hSize
  rw [hi] at hInN ⊢
  have hN := finitePointWindowCount_inter_of_count_one (B := B) (x n) i hInN (hS.trans hOne)
  have he : (if x n i ∈ B then (1 : ℕ) else 0) = (if radialSpectralPoint p q ∈ B then 1 else 0) :=
    hN.symm.trans (hSB.trans hModel)
  by_cases hx : x n i ∈ B <;> by_cases hp : radialSpectralPoint p q ∈ B <;> simp_all

end PlanarPoissonSample

end NHBandPoisson
