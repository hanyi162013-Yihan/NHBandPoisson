module

public import NHBandPoisson.LocallyFiniteVagueSecondCountable

/-! For points with an escaping spectral coordinate, the countable atom sum
is measurable. Coordinatewise convergence of finite radial arrays to it
implies vague convergence by truncating outside the support of each test. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical CompactlySupported ENNReal Topology

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def escapesSpectralBalls (π : X → ℂ) (p : ℕ → X) : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ j ≥ N, (r : ℝ) < ‖π (p j)‖

theorem measurableSet_escapesSpectralBalls {π : X → ℂ} (hπ : Measurable π) :
    MeasurableSet {p : ℕ → X | escapesSpectralBalls π p} := by
  have hE : {p : ℕ → X | escapesSpectralBalls π p} =
      ⋂ r : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, ⋂ _ : N ≤ j, {p | (r : ℝ) < ‖π (p j)‖} := by
    ext p
    simp [escapesSpectralBalls]
  rw [hE]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const
      ((hπ.comp (measurable_pi_apply j)).norm)

theorem isLocallyFiniteMeasure_sum_orderedDirac {π : X → ℂ} (hπ : Continuous π)
    {p : ℕ → X} (hp : escapesSpectralBalls π p) :
    IsLocallyFiniteMeasure (Measure.sum fun j : ℕ ↦ Measure.dirac (p j)) := by
  constructor
  intro x
  obtain ⟨r, hr⟩ := exists_nat_gt ‖π x‖
  obtain ⟨N, hN⟩ := hp r
  let U := π ⁻¹' ball (0 : ℂ) (r : ℝ)
  have hU : IsOpen U := isOpen_ball.preimage hπ
  have hx : x ∈ U := by
    change π x ∈ ball (0 : ℂ) (r : ℝ)
    simpa [mem_ball, dist_zero_right] using hr
  refine ⟨U, hU.mem_nhds hx, ?_⟩
  rw [Measure.sum_apply _ hU.measurableSet, tsum_eq_sum (s := Finset.range N)]
  · exact ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top _ _
  · intro j hj
    have hOut : p j ∉ U := by
      change π (p j) ∉ ball (0 : ℂ) (r : ℝ)
      rw [mem_ball, dist_zero_right]
      exact (hN j (Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h)))).not_gt
    rw [Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_notMem hOut]

def orderedAtomObservation [T1Space X] {π : X → ℂ} (hπ : Continuous π) (p : ℕ → X) :
    LocallyFiniteBorelObservation X :=
  if h : escapesSpectralBalls π p then
    ⟨Measure.sum (fun j : ℕ ↦ Measure.dirac (p j)), isLocallyFiniteMeasure_sum_orderedDirac hπ h⟩
  else finite (FiniteBorelObservation.ofAtoms (∅ : Finset ℕ) p)

theorem orderedAtomObservation_measure_of_escape [T1Space X] {π : X → ℂ} (hπ : Continuous π)
    {p : ℕ → X} (hp : escapesSpectralBalls π p) :
    (orderedAtomObservation hπ p).measure = Measure.sum (fun j : ℕ ↦ Measure.dirac (p j)) := by
  rw [orderedAtomObservation, dite_eq_left hp]

theorem exists_spectral_bound_on_compactTest {π : X → ℂ} (hπ : Continuous π) (f : C_c(X, ℝ)) :
    ∃ r : ℕ, ∀ x, (r : ℝ) ≤ ‖π x‖ → f x = 0 := by
  obtain ⟨R, _, hR⟩ := (f.hasCompactSupport.image hπ).isBounded.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨r, hr⟩ := exists_nat_gt R
  refine ⟨r, fun x hx ↦ ?_⟩
  by_contra h
  have hIn := hR ⟨x, subset_tsupport _ (Function.mem_support.mpr h), rfl⟩
  rw [mem_ball, dist_zero_right] at hIn
  exact (hr.le.trans hx).not_gt hIn

theorem testIntegral_orderedAtomObservation_eq_prefix [T1Space X] {π : X → ℂ} (hπ : Continuous π)
    {p : ℕ → X} (hp : escapesSpectralBalls π p) (f : C_c(X, ℝ)) (N : ℕ)
    (hZero : ∀ j ≥ N, f (p j) = 0) :
    testIntegral f (orderedAtomObservation hπ p) = ∑ j ∈ Finset.range N, f (p j) := by
  have hI : Integrable f (orderedAtomObservation hπ p).measure := f.integrable
  unfold testIntegral
  rw [orderedAtomObservation_measure_of_escape hπ hp] at hI ⊢
  rw [integral_sum_measure hI]
  simp_rw [integral_dirac]
  exact tsum_eq_sum fun j hj ↦ hZero j (Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h)))

theorem tendsto_finiteOrderedAtoms_of_orderedConvergence [T1Space X] {π : X → ℂ} (hπ : Continuous π)
    {p : ℕ → X} (hp : escapesSpectralBalls π p) (pₙ : ℕ → ℕ → X) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hMono : ∀ n j k, j ≤ k → k < m n → ‖π (pₙ n j)‖ ≤ ‖π (pₙ n k)‖)
    (hT : Tendsto pₙ atTop (𝓝 p)) :
    Tendsto (fun n ↦ finite (FiniteBorelObservation.ofAtoms (Finset.range (m n)) (pₙ n))) atTop
      (𝓝 (orderedAtomObservation hπ p)) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  obtain ⟨r, hr⟩ := exists_spectral_bound_on_compactTest hπ f
  obtain ⟨N, hN⟩ := hp r
  rw [testIntegral_orderedAtomObservation_eq_prefix hπ hp f N (fun j hj ↦ hr _ (hN j hj).le)]
  have hOutside : ∀ᶠ n in atTop, (r : ℝ) < ‖π (pₙ n N)‖ :=
    (((continuous_norm.comp hπ).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hT N)).eventually
      (lt_mem_nhds (hN N le_rfl)))
  refine (tendsto_finsetSum _ (fun j _ ↦ f.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp hT j))).congr' ?_
  filter_upwards [hm.eventually_ge_atTop (N + 1), hOutside] with n hn ho
  rw [testIntegral_finite_ofAtoms]
  apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_of_succ_le hn))
  intro j hj hNot
  have hNj : N ≤ j := Nat.le_of_not_gt (fun h ↦ hNot (Finset.mem_range.mpr h))
  exact hr _ (ho.le.trans (hMono n N j hNj (Finset.mem_range.mp hj)))

theorem measurable_orderedAtomObservation [T2Space X] [RegularSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {π : X → ℂ} (hπ : Continuous π) :
    Measurable (orderedAtomObservation hπ) := by
  let F (n : ℕ) (p : ℕ → X) :=
    if escapesSpectralBalls π p then finite (FiniteBorelObservation.ofAtoms (Finset.range n) p)
    else finite (FiniteBorelObservation.ofAtoms (∅ : Finset ℕ) p)
  have hF (n : ℕ) : Measurable (F n) :=
    (continuous_finite_ofAtoms (Finset.range n)).measurable.ite
      (measurableSet_escapesSpectralBalls hπ.measurable) (continuous_finite_ofAtoms (∅ : Finset ℕ)).measurable
  apply measurable_of_tendsto_metrizable hF
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases h : escapesSpectralBalls π p
  · simp only [F, h, ite_true]
    apply tendsto_iff_testIntegral.mpr
    intro f
    obtain ⟨r, hr⟩ := exists_spectral_bound_on_compactTest hπ f
    obtain ⟨N, hN⟩ := h r
    rw [testIntegral_orderedAtomObservation_eq_prefix hπ h f N (fun j hj ↦ hr _ (hN j hj).le)]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [testIntegral_finite_ofAtoms]
    apply Finset.sum_subset (Finset.range_subset_range.mpr hn)
    intro j _ hNot
    exact hr _ (hN j (Nat.le_of_not_gt (fun h' ↦ hNot (Finset.mem_range.mpr h')))).le
  · simp only [F, orderedAtomObservation, h, ite_false, dite_false]
    exact tendsto_const_nhds

end NHBandPoisson.LocallyFiniteBorelObservation
