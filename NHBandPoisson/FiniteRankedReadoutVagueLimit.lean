module

public import NHBandPoisson.PlanarVagueWindowContinuity
public import NHBandPoisson.RadialRankWindowMembership
public import NHBandPoisson.MarkedSpectralCouplingCounts

/-! Vague convergence of finite counting measures to a configuration
with distinct radii gives convergence of each fixed radial order statistic. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal CompactlySupported Classical

namespace NHBandPoisson

theorem real_ofFinite_eq_finitePointWindowCount {I : Type*} [Fintype I] (x : I → ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    (PlanarVagueMeasure.ofFinite x).measure.real B = (finitePointWindowCount x B : ℝ) := by
  have h : (PlanarVagueMeasure.ofFinite x).measure B = (finitePointWindowCount x B : ℝ≥0∞) := by
    simp only [PlanarVagueMeasure.ofFinite, Measure.finsetSum_apply, Measure.dirac_apply' _ hB,
      Set.indicator, Pi.one_apply, finitePointWindowCount]
    rw [← Finset.sum_filter]
    simp
  rw [measureReal_def, h, ENNReal.toReal_natCast]

theorem eventually_finitePointWindowCount_eq_of_vague {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (x : ∀ n, I n → ℂ) {p : PlanarVagueMeasure}
    (hV : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (x n)) atTop (𝓝 p))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hFront : p.measure (frontier B) = 0) {k : ℕ} (hMass : p.measure B = k) :
    ∀ᶠ n in atTop, finitePointWindowCount (x n) B = k := by
  have h := (PlanarVagueMeasure.continuousAt_windowMass hB hBb.isCompact_closure hFront).tendsto.comp hV
  change Tendsto (fun n ↦ (PlanarVagueMeasure.ofFinite (x n)).measure.real B) atTop (𝓝 (p.measure.real B)) at h
  simp_rw [real_ofFinite_eq_finitePointWindowCount _ hB, measureReal_def, hMass, ENNReal.toReal_natCast] at h
  exact eventually_eq_of_natCast_tendsto h

theorem eventually_exists_finitePoint_mem_open_of_vague {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (x : ∀ n, I n → ℂ) {p : PlanarVagueMeasure}
    (hV : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (x n)) atTop (𝓝 p))
    {U : Set ℂ} (hU : IsOpen U) {w : ℂ} (hw : w ∈ U)
    (hAtom : Measure.dirac w ≤ p.measure) :
    ∀ᶠ n in atTop, ∃ i, x n i ∈ U := by
  obtain ⟨f, hOne, hCompact, hSupport, hRange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hU (singleton_subset_iff.mpr hw)
  let g : C_c(ℂ, ℝ) := ⟨f, hCompact⟩
  have hPos : 0 < PlanarVagueMeasure.testIntegral g p := by
    have h := integral_mono_measure hAtom (Eventually.of_forall (fun z ↦ (hRange z).1)) g.integrable
    rw [integral_dirac] at h
    have he : g w = 1 := hOne (mem_singleton w)
    change g w ≤ PlanarVagueMeasure.testIntegral g p at h
    rw [he] at h
    exact zero_lt_one.trans_le h
  filter_upwards [(PlanarVagueMeasure.tendsto_iff_testIntegral.mp hV g).eventually (Ioi_mem_nhds hPos)] with n hn
  rw [PlanarVagueMeasure.testIntegral_ofFinite] at hn
  by_contra! he
  have hZero i : g (x n i) = 0 := Function.notMem_support.mp
    (fun hi ↦ he i (hSupport (subset_tsupport _ hi)))
  simp [hZero] at hn

theorem measure_ball_eq_card_prefix_of_enumeration {p : PlanarVagueMeasure} {v : ℕ → ℂ}
    (hAtoms : p.measure = Measure.sum (fun j ↦ Measure.dirac (v j)))
    {r : ℝ} {k : ℕ} (hCount : ∀ j, ‖v j‖ < r ↔ j < k) :
    p.measure (ball 0 r) = k := by
  rw [hAtoms, Measure.sum_apply _ measurableSet_ball, tsum_eq_sum (s := Finset.range k)]
  · have hOne (j : ℕ) (hj : j ∈ Finset.range k) :
        Measure.dirac (v j) (ball 0 r) = 1 :=
      Measure.dirac_apply_of_mem (mem_ball_zero_iff.mpr ((hCount j).mpr (Finset.mem_range.mp hj)))
    rw [Finset.sum_congr rfl hOne]
    simp
  · intro j hj
    rw [Measure.dirac_apply' _ measurableSet_ball]
    exact indicator_of_notMem (fun h ↦ hj (Finset.mem_range.mpr ((hCount j).mp (mem_ball_zero_iff.mp h)))) _

theorem eventually_finitePointWindowCount_ball_of_enumeration {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (x : ∀ n, I n → ℂ) {p : PlanarVagueMeasure}
    (hV : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (x n)) atTop (𝓝 p))
    {v : ℕ → ℂ} (hAtoms : p.measure = Measure.sum (fun j ↦ Measure.dirac (v j)))
    {r : ℝ} {k : ℕ} (hCount : ∀ j, ‖v j‖ < r ↔ j < k) (hNe : ∀ j, ‖v j‖ ≠ r) :
    ∀ᶠ n in atTop, finitePointWindowCount (x n) (ball 0 r) = k := by
  refine eventually_finitePointWindowCount_eq_of_vague x hV measurableSet_ball isBounded_ball ?_
    (measure_ball_eq_card_prefix_of_enumeration hAtoms hCount)
  apply measure_mono_null frontier_ball_subset_sphere
  rw [hAtoms, Measure.sum_apply _ isClosed_sphere.measurableSet]
  have h0 (j : ℕ) : Measure.dirac (v j) (sphere 0 r) = 0 := by
    rw [Measure.dirac_apply' _ isClosed_sphere.measurableSet]
    exact indicator_of_notMem (by simpa only [mem_sphere, dist_zero_right] using hNe j) _
  simp_rw [h0, tsum_zero]

theorem finiteRankedReadout_eq_of_ball_counts {I : Type*} [Fintype I] [LinearOrder I]
    (x : I → ℂ) {a b : ℝ} {i : I} {q : ℕ} (hiA : a < ‖x i‖) (hiB : ‖x i‖ < b)
    (hA : finitePointWindowCount x (ball 0 a) = q)
    (hB : finitePointWindowCount x (ball 0 b) = q + 1) :
    finiteRankedReadout (fun j ↦ ‖x j‖) x 0 q = x i := by
  let A := Finset.univ.filter (fun j ↦ x j ∈ ball 0 a)
  let B := Finset.univ.filter (fun j ↦ x j ∈ ball 0 b)
  have hAB : A ⊆ B := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ball_subset_ball
    (hiA.trans hiB).le (Finset.mem_filter.mp hj).2⟩
  have hDi : i ∈ B \ A := by
    simp [A, B, hiB, not_lt_of_ge hiA.le]
  have hOne : (B \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset hAB]
    change finitePointWindowCount x (ball 0 b) - finitePointWindowCount x (ball 0 a) = 1
    rw [hB, hA]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hOne
  have hij : i = j := Finset.mem_singleton.mp (hj ▸ hDi)
  subst j
  have hKey (j : I) : toLex (‖x j‖, j) < toLex (‖x i‖, i) ↔ j ∈ A := by
    simp only [Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (h | ⟨he, hlt⟩)
      · have hjB : j ∈ B := by simp [B, h.trans hiB]
        by_contra hn
        have he := Finset.mem_singleton.mp (hj ▸ Finset.mem_sdiff.mpr ⟨hjB, hn⟩)
        exact (h.ne (congrArg (fun l ↦ ‖x l‖) he)).elim
      · have hjB : j ∈ B := by simp [B, he, hiB]
        by_contra hn
        have he := Finset.mem_singleton.mp (hj ▸ Finset.mem_sdiff.mpr ⟨hjB, hn⟩)
        exact hlt.ne he
    · intro hn
      exact Or.inl ((mem_ball_zero_iff.mp (Finset.mem_filter.mp hn).2).trans hiA)
  have hTie : finiteTieRank (fun j ↦ ‖x j‖) i = q := by
    unfold finiteTieRank finiteStrictRank
    rw [Fintype.card_subtype]
    have he : Finset.univ.filter (fun j ↦ toLex (‖x j‖, j) < toLex (‖x i‖, i)) = A := by
      ext j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hKey j
    exact (congrArg Finset.card he).trans hA
  exact finiteRankedReadout_eq x 0 hTie

set_option maxHeartbeats 4500000 in
theorem tendsto_finiteRankedReadout_of_vague {I : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, LinearOrder (I n)]
    (x : ∀ n, I n → ℂ) {p : PlanarVagueMeasure}
    (hV : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (x n)) atTop (𝓝 p))
    {v : ℕ → ℂ} (hOrder : StrictMono (fun j ↦ ‖v j‖))
    (hAtoms : p.measure = Measure.sum (fun j ↦ Measure.dirac (v j))) :
    Tendsto (fun n ↦ finiteRankedReadout (fun i ↦ ‖x n i‖) (x n) 0) atTop (𝓝 v) := by
  apply tendsto_pi_nhds.mpr
  intro q
  let b := (‖v q‖ + ‖v (q + 1)‖) / 2
  have hb₀ : ‖v q‖ < b := by dsimp [b]; linarith [hOrder (Nat.lt_succ_self q)]
  have hb₁ : b < ‖v (q + 1)‖ := by dsimp [b]; linarith [hOrder (Nat.lt_succ_self q)]
  obtain ⟨a, ha, haLow⟩ : ∃ a : ℝ, a < ‖v q‖ ∧ ∀ j < q, ‖v j‖ < a := by
    cases q with
    | zero => exact ⟨-1, by linarith [norm_nonneg (v 0)], fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    | succ q =>
        let a := (‖v q‖ + ‖v (q + 1)‖) / 2
        have hs := hOrder (Nat.lt_succ_self q)
        exact ⟨a, by dsimp [a]; linarith, fun j hj ↦
          (hOrder.monotone (Nat.lt_succ_iff.mp hj)).trans_lt (by dsimp [a]; linarith)⟩
  have hAC j : ‖v j‖ < a ↔ j < q := ⟨fun hj ↦ by
    by_contra! h
    exact (hj.trans ha).not_ge (hOrder.monotone h), haLow j⟩
  have hAN j : ‖v j‖ ≠ a := by
    by_cases h : j < q
    · exact (haLow j h).ne
    · exact (ha.trans_le (hOrder.monotone (le_of_not_gt h))).ne'
  have hBC j : ‖v j‖ < b ↔ j < q + 1 := ⟨fun hj ↦ by
    by_contra! h
    exact (hj.trans hb₁).not_ge (hOrder.monotone h), fun hj ↦
      (hOrder.monotone (Nat.lt_succ_iff.mp hj)).trans_lt hb₀⟩
  have hBN j : ‖v j‖ ≠ b := by
    by_cases h : j < q + 1
    · exact ((hBC j).mpr h).ne
    · exact (hb₁.trans_le (hOrder.monotone (le_of_not_gt h))).ne'
  have hA := eventually_finitePointWindowCount_ball_of_enumeration x hV hAtoms hAC hAN
  have hB := eventually_finitePointWindowCount_ball_of_enumeration x hV hAtoms hBC hBN
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U := ball (v q) ε ∩ {z : ℂ | a < ‖z‖} ∩ {z : ℂ | ‖z‖ < b}
  have hU : IsOpen U := (isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)).inter
    (isOpen_lt continuous_norm continuous_const)
  have hMem : v q ∈ U := ⟨⟨mem_ball_self hε, ha⟩, hb₀⟩
  have hAtom : Measure.dirac (v q) ≤ p.measure := hAtoms.symm ▸ Measure.le_sum (fun j : ℕ ↦ Measure.dirac (v j)) q
  have hNear := eventually_exists_finitePoint_mem_open_of_vague x hV hU hMem hAtom
  filter_upwards [hA, hB, hNear] with n hnA hnB hn
  obtain ⟨i, hi⟩ := hn
  rw [finiteRankedReadout_eq_of_ball_counts (x n) hi.1.2 hi.2 hnA hnB]
  exact hi.1.1

end NHBandPoisson
