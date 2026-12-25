module

public import NHBandPoisson.PoissonNearestAtomDistanceMonotonicity
public import NHBandPoisson.PoissonNearestAtomCoincidenceBounds

/-! The nearest atom at the origin localizes all nearest selections
from a bounded set of centers inside one finite Poisson window. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def boundedNearestRange {J : Type*} (a : J → ℂ) (p : State) : Set ℂ :=
  range (fun j ↦ nearestAtomAt (a j) p)

theorem boundedNearestRange_subset_ball {J : Type*} (a : J → ℂ) (p : State) {R r : ℝ}
    (hA : ∀ j, ‖a j‖ ≤ R) (hr : ‖nearestAtomAt 0 p‖ < r)
    (hI : ∀ j, Injective (fun k ↦ dist (radialSpectralPoint p k) (a j)))
    (hT : ∀ j, Tendsto (fun k ↦ dist (radialSpectralPoint p k) (a j)) atTop atTop) :
    boundedNearestRange a p ⊆ ball 0 (2*R + r) := by
  rintro _ ⟨j, rfl⟩
  let u := nearestAtomAt (a j) p
  let v := nearestAtomAt 0 p
  have hNear : dist u (a j) ≤ dist v (a j) := by
    by_cases h : u = v
    · rw [h]
    · rw [show v = nearestAtomAt 0 p from rfl, nearestAtomAt_eq_radialSpectralPoint_label] at h ⊢
      exact (dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (a j) p (hI j) (hT j) _ h).le
  have h1 := dist_triangle u (a j) (0 : ℂ)
  have h2 := dist_triangle v (0 : ℂ) (a j)
  rw [dist_zero_right, dist_zero_right] at h1
  rw [dist_zero_right, dist_zero_left] at h2
  exact mem_ball_zero_iff.mpr (by linarith only [h1, h2, hNear, hA j, hr])

set_option maxHeartbeats 8500000 in
theorem ae_boundedNearestRange_finite_and_ncard_le {J : Type*} [Countable J] (a : J → ℂ) {R : ℝ}
    (hA : ∀ j, ‖a j‖ ≤ R) :
    ∀ᵐ p ∂law, (boundedNearestRange a p).Finite ∧ ∀ r : ℝ, ‖nearestAtomAt 0 p‖ < r →
      (boundedNearestRange a p).ncard ≤ borelWindowCount (ball 0 (2*R + r)) p := by
  have hGood : ∀ᵐ p ∂law, ∀ j, Injective (fun k ↦ dist (radialSpectralPoint p k) (a j)) ∧
      Tendsto (fun k ↦ dist (radialSpectralPoint p k) (a j)) atTop atTop :=
    ae_all_iff.mpr fun j ↦ (ae_distinct_radialSpectralPoint_distances (a j)).and
      (ae_tendsto_radialSpectralPoint_dist_atTop (a j))
  filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, ae_tendsto_radialSpectralPoint_dist_atTop 0, hGood]
    with p hAtoms hZero hGood
  let U := boundedNearestRange a p
  have hBound (r : ℝ) (hr : ‖nearestAtomAt 0 p‖ < r) : U ⊆ ball 0 (2*R + r) :=
    boundedNearestRange_subset_ball a p hA hr (fun j ↦ (hGood j).1) (fun j ↦ (hGood j).2)
  have hF : U.Finite := by
    let r := ‖nearestAtomAt 0 p‖ + 1
    have hr : ‖nearestAtomAt 0 p‖ < r := lt_add_one _
    let s := 2*R + r
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hZero.eventually_ge_atTop s)
    apply ((finite_Iio n).image (radialSpectralPoint p)).subset
    rintro u ⟨j, rfl⟩
    have hm : nearestAtomAt (a j) p ∈ U := mem_range_self j
    have hlt := mem_ball.mp (hBound r hr hm)
    change nearestAtomAt (a j) p ∈ radialSpectralPoint p '' Iio n
    rw [nearestAtomAt_eq_radialSpectralPoint_label] at hlt ⊢
    exact ⟨_, mem_Iio.mpr (lt_of_not_ge fun h ↦ (hn _ h).not_gt hlt), rfl⟩
  refine ⟨hF, fun r hr ↦ ?_⟩
  have hMass : (U.ncard : ℝ≥0∞) ≤ atoms p U := by
    let T := hF.toFinset
    have hT : (T : Set ℂ) = U := hF.coe_toFinset
    calc
      _ = ∑ _ ∈ T, (1 : ℝ≥0∞) := by rw [ncard_eq_toFinset_card U hF]; simp [T]
      _ ≤ ∑ u ∈ T, atoms p {u} := by
        apply Finset.sum_le_sum
        intro u hu
        have hu' : u ∈ U := hF.mem_toFinset.mp hu
        obtain ⟨j, rfl⟩ := hu'
        exact one_le_atoms_singleton_nearestAtomAt (a j) p hAtoms
      _ = _ := by rw [sum_measure_singleton, hT]
  have hc := hMass.trans (measure_mono (μ := atoms p) (hBound r hr))
  rw [atoms_apply_eq_borelWindowCount measurableSet_ball isBounded_ball] at hc
  exact_mod_cast hc

theorem real_law_norm_nearestAtomAt_zero_ge_le {r : ℝ} (hr : 0 ≤ r) :
    law.real {p | r ≤ ‖nearestAtomAt 0 p‖} ≤ Real.exp (-(Real.pi*r^2)) := by
  let B := ball (0 : ℂ) r
  have hSub : ∀ᵐ p ∂law, r ≤ ‖nearestAtomAt 0 p‖ → borelWindowCount B p = 0 := by
    filter_upwards [ae_translatedRadialSpectralPoint_order_and_atoms 0] with p h hp
    by_contra hn
    have hN := nearestAtomAt_mem_ball_of_count_pos 0 p h.1 h.2 (Nat.pos_of_ne_zero hn)
    exact hp.not_gt (mem_ball_zero_iff.mp hN)
  have hLe := measure_mono_ae (μ := law) (s := {p | r ≤ ‖nearestAtomAt 0 p‖})
    (t := borelWindowCount B ⁻¹' {0}) hSub
  have h := ENNReal.toReal_mono (measure_ne_top law _) hLe
  rw [← Measure.map_apply (measurable_borelWindowCount measurableSet_ball) (measurableSet_singleton 0),
    map_law_borelWindowCount measurableSet_ball isBounded_ball] at h
  have hRate : ((volume (ball (0 : ℂ) r)).toNNReal : ℝ) = Real.pi*r^2 := volumeReal_complex_ball 0 hr
  change law.real {p | r ≤ ‖nearestAtomAt 0 p‖} ≤ _
  simpa only [← measureReal_def, poissonMeasure_real_singleton, hRate, pow_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one] using h

theorem real_law_boundedNearestRange_ncard_ge_le {J : Type*} [Countable J] (a : J → ℂ) {R r : ℝ}
    (hA : ∀ j, ‖a j‖ ≤ R) (hr : 0 ≤ r) (k : ℕ) :
    law.real {p | k ≤ (boundedNearestRange a p).ncard} ≤
      Real.exp (-(Real.pi*r^2)) +
        (poissonMeasure (volume (ball (0 : ℂ) (2*R + r))).toNNReal).real (Ici k) := by
  let B := ball (0 : ℂ) (2*R + r)
  let A := {p | r ≤ ‖nearestAtomAt 0 p‖}
  let C := borelWindowCount B ⁻¹' Ici k
  have hSub : ∀ᵐ p ∂law, p ∈ {p | k ≤ (boundedNearestRange a p).ncard} → p ∈ A ∪ C := by
    filter_upwards [ae_boundedNearestRange_finite_and_ncard_le a hA] with p hp hk
    by_cases h : p ∈ A
    · exact Or.inl h
    · have hlt : ‖nearestAtomAt 0 p‖ < r := lt_of_not_ge h
      exact Or.inr ((show k ≤ (boundedNearestRange a p).ncard from hk).trans (hp.2 r hlt))
  have hC : law.real C = (poissonMeasure (volume B).toNNReal).real (Ici k) := by
    rw [show C = borelWindowCount B ⁻¹' Ici k from rfl, ← map_measureReal_apply
      (measurable_borelWindowCount measurableSet_ball) measurableSet_Ici,
      map_law_borelWindowCount measurableSet_ball isBounded_ball]
  calc
    _ ≤ law.real (A ∪ C) := ENNReal.toReal_mono (measure_ne_top law _) (measure_mono_ae hSub)
    _ ≤ law.real A + law.real C := measureReal_union_le _ _
    _ ≤ _ := add_le_add (real_law_norm_nearestAtomAt_zero_ge_le hr) hC.le

end NHBandPoisson.PlanarPoissonSample
