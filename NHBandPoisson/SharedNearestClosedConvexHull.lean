module

public import NHBandPoisson.PoissonSharedNearestFamilyDensity
public import Mathlib.Analysis.Convex.Hull

/-! A family of centers has the same competitor disks as its closed
convex hull. The shared-nearest position law therefore depends only
on that hull. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set

namespace NHBandPoisson.PlanarPoissonSample

theorem sq_dist_difference_complex (z w c : ℂ) :
    dist w c^2 - dist z c^2 =
      ‖w‖^2 - ‖z‖^2 - (2 * (w.re - z.re) * c.re + 2 * (w.im - z.im) * c.im) := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem convex_noncompetingCenters (z w : ℂ) : Convex ℝ {c | dist z c ≤ dist w c} := by
  let L := (2 * (w.re - z.re)) • Complex.reCLM.toLinearMap + (2 * (w.im - z.im)) • Complex.imCLM.toLinearMap
  have hEq : {c | dist z c ≤ dist w c} = L ⁻¹' Iic (‖w‖^2 - ‖z‖^2) := by
    ext c
    change dist z c ≤ dist w c ↔
      2 * (w.re - z.re) * c.re + 2 * (w.im - z.im) * c.im ≤ ‖w‖^2 - ‖z‖^2
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
    constructor <;> intro h <;> linarith only [h, sq_dist_difference_complex z w c]
  rw [hEq]
  exact (convex_Iic _).linear_preimage L

theorem isClosed_noncompetingCenters (z w : ℂ) : IsClosed {c | dist z c ≤ dist w c} :=
  isClosed_le (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)

def nearestCompetitorDiskUnion (S : Set ℂ) (z : ℂ) : Set ℂ :=
  ⋃ c ∈ S, ball c (dist z c)

theorem nearestCompetitorDiskUnion_closure_convexHull (S : Set ℂ) (z : ℂ) :
    nearestCompetitorDiskUnion (closure (convexHull ℝ S)) z = nearestCompetitorDiskUnion S z := by
  ext w
  simp only [nearestCompetitorDiskUnion, mem_iUnion, mem_ball, exists_prop]
  constructor
  · rintro ⟨c, hc, hlt⟩
    by_contra hNo
    have hSub : S ⊆ {b | dist z b ≤ dist w b} := fun b hb ↦ le_of_not_gt (fun h ↦ hNo ⟨b, hb, h⟩)
    have hCl := closure_minimal (convexHull_min hSub (convex_noncompetingCenters z w))
      (isClosed_noncompetingCenters z w)
    exact (not_lt_of_ge (hCl hc)) hlt
  · rintro ⟨c, hc, hlt⟩
    exact ⟨c, subset_closure (subset_convexHull ℝ S hc), hlt⟩

theorem iUnion_ball_eq_nearestCompetitorDiskUnion_range {I : Type*} (c : I → ℂ) (z : ℂ) :
    (⋃ i, ball (c i) (dist z (c i))) = nearestCompetitorDiskUnion (range c) z := by
  ext w
  simp only [nearestCompetitorDiskUnion, mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨c i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩

theorem sharedNearestFamilyDensity_eq_of_closedConvexHull {I J : Type*} (c : I → ℂ) (d : J → ℂ)
    (h : closure (convexHull ℝ (range c)) = closure (convexHull ℝ (range d))) :
    sharedNearestFamilyDensity c = sharedNearestFamilyDensity d := by
  funext z
  rw [sharedNearestFamilyDensity_eq, sharedNearestFamilyDensity_eq,
    iUnion_ball_eq_nearestCompetitorDiskUnion_range c z, iUnion_ball_eq_nearestCompetitorDiskUnion_range d z,
    ← nearestCompetitorDiskUnion_closure_convexHull (range c) z,
    ← nearestCompetitorDiskUnion_closure_convexHull (range d) z, h]

theorem real_sharedNearestFamily_mem_eq_of_closedConvexHull {I J : Type*} [Countable I] [Countable J]
    (c : I → ℂ) (d : J → ℂ) (i₀ : I) (j₀ : J)
    (hC : Bornology.IsBounded (range c)) (hD : Bornology.IsBounded (range d))
    (h : closure (convexHull ℝ (range c)) = closure (convexHull ℝ (range d)))
    {B : Set ℂ} (hB : MeasurableSet B) :
    law.real (sharedNearestFamilyEvent c i₀ ∩ nearestAtomAt (c i₀) ⁻¹' B) =
      law.real (sharedNearestFamilyEvent d j₀ ∩ nearestAtomAt (d j₀) ⁻¹' B) := by
  rw [real_sharedNearestFamily_mem_eq_integral_of_measurable c i₀ hC hB,
    real_sharedNearestFamily_mem_eq_integral_of_measurable d j₀ hD hB,
    sharedNearestFamilyDensity_eq_of_closedConvexHull c d h]

end NHBandPoisson.PlanarPoissonSample
