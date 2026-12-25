module

public import NHBandPoisson.PoissonSharedNearestFamilyReadout
public import NHBandPoisson.PoissonSharedNearestDensity

/-! A bounded countable family of centers shares its nearest atom with
an exact position density determined by the union of competitor disks. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def sharedNearestFamilyDensity {I : Type*} (c : I → ℂ) : ℂ → ℝ :=
  exclusionDensity (sharedNearestFamilyForbidden c)

theorem sharedNearestFamilyDensity_eq {I : Type*} (c : I → ℂ) (z : ℂ) :
    sharedNearestFamilyDensity c z = Real.exp (-volume.real (⋃ i, ball (c i) (dist z (c i)))) := by
  rw [sharedNearestFamilyDensity, exclusionDensity, sharedNearestFamilyForbidden_section]

theorem measurable_sharedNearestFamilyDensity {I : Type*} (c : I → ℂ) :
    Measurable (sharedNearestFamilyDensity c) :=
  measurable_exclusionDensity (measurableSet_sharedNearestFamilyForbidden c)

theorem sharedNearestFamilyForbidden_subset_ball {I : Type*} (c : I → ℂ) {K r : ℝ}
    (hK : ∀ i, ‖c i‖ ≤ K) {z : ℂ} (hz : z ∈ ball 0 r) :
    Prod.mk z ⁻¹' sharedNearestFamilyForbidden c ⊆ ball 0 (r + 2*K + 1) := by
  rw [sharedNearestFamilyForbidden_section]
  intro w hw
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  have h1 := dist_triangle w (c i) (0 : ℂ)
  have h2 := dist_triangle z (0 : ℂ) (c i)
  rw [dist_zero_right, dist_zero_right] at h1
  rw [dist_zero_right, dist_zero_left] at h2
  exact mem_ball_zero_iff.mpr (by linarith only [h1, h2, mem_ball_zero_iff.mp hz, hK i, mem_ball.mp hi])

set_option maxHeartbeats 9500000 in
theorem real_sharedNearestFamily_mem_eq_integral {I : Type*} [Countable I] (c : I → ℂ) (i₀ : I)
    (hC : Bornology.IsBounded (range c)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    law.real (sharedNearestFamilyEvent c i₀ ∩ nearestAtomAt (c i₀) ⁻¹' B) =
      ∫ z in B, sharedNearestFamilyDensity c z := by
  obtain ⟨K, hK₀, hK⟩ := hC.subset_ball_lt 0 (0 : ℂ)
  have hCnorm (i : I) : ‖c i‖ ≤ K := (mem_ball_zero_iff.mp (hK (mem_range_self i))).le
  obtain ⟨r, hr, hrange⟩ := hBb.subset_ball_lt 0 (0 : ℂ)
  let D := ball (0 : ℂ) (r + 2*K + 1)
  have hRad : r ≤ r + 2*K + 1 := by linarith only [hK₀]
  have hDPos : volume D ≠ 0 := (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (hr.trans_le hRad)⟩).ne'
  have hBD : B ⊆ D := hrange.trans (ball_subset_ball hRad)
  have hGuard (z : ℂ) (hz : z ∈ B) : Prod.mk z ⁻¹' sharedNearestFamilyForbidden c ⊆ D :=
    sharedNearestFamilyForbidden_subset_ball c hCnorm (hrange hz)
  have hQ := (measurableSet_sharedNearestFamilyEvent c i₀).inter ((measurable_nearestAtomAt (c i₀)) hB)
  apply real_exclusionReadout_eq_integral_of_ae_indicator hB measurableSet_ball isBounded_ball hDPos hBD
    (measurableSet_sharedNearestFamilyForbidden c) hGuard hQ
  have hGood : ∀ᵐ p ∂law, ∀ i, Injective (fun j ↦ dist (radialSpectralPoint p j) (c i)) ∧
      Tendsto (fun j ↦ dist (radialSpectralPoint p j) (c i)) atTop atTop :=
    ae_all_iff.mpr (fun i ↦ (ae_distinct_radialSpectralPoint_distances (c i)).and
      (ae_tendsto_radialSpectralPoint_dist_atTop (c i)))
  filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, hGood] with p ha hp x hx
  exact competitorFreeCandidateCount_eq_indicator_sharedNearestFamily c i₀ p x B D hBD hGuard
    (fun i j h ↦ (hp i₀).1 (congrArg (fun w : ℂ ↦ dist w (c i₀)) h)) ha hx
    (fun i ↦ (hp i).1) (fun i ↦ (hp i).2)

theorem integrable_sharedNearestFamilyDensity {I : Type*} (c : I → ℂ) (i₀ : I)
    (hC : Bornology.IsBounded (range c)) : Integrable (sharedNearestFamilyDensity c) volume := by
  obtain ⟨K, _, hK⟩ := hC.subset_ball_lt 0 (0 : ℂ)
  have hCnorm (i : I) : ‖c i‖ ≤ K := (mem_ball_zero_iff.mp (hK (mem_range_self i))).le
  have hI : Integrable (sharedNearestDensity (c i₀) (c i₀)) volume := integrable_sharedNearestDensity _ _
  apply hI.mono (measurable_sharedNearestFamilyDensity c).aestronglyMeasurable
  filter_upwards with z
  rw [sharedNearestFamilyDensity_eq, sharedNearestDensity, union_self,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hSub : (⋃ i, ball (c i) (dist z (c i))) ⊆ ball 0 (‖z‖ + 1 + 2*K + 1) := by
    rw [← sharedNearestFamilyForbidden_section]
    exact sharedNearestFamilyForbidden_subset_ball c hCnorm (mem_ball_zero_iff.mpr (lt_add_one _))
  exact measureReal_mono (subset_iUnion (fun i ↦ ball (c i) (dist z (c i))) i₀)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hSub))

theorem real_sharedNearestFamily_mem_eq_integral_of_measurable {I : Type*} [Countable I]
    (c : I → ℂ) (i₀ : I) (hC : Bornology.IsBounded (range c)) {B : Set ℂ} (hB : MeasurableSet B) :
    law.real (sharedNearestFamilyEvent c i₀ ∩ nearestAtomAt (c i₀) ⁻¹' B) =
      ∫ z in B, sharedNearestFamilyDensity c z :=
  real_inter_preimage_eq_integral_of_boundedBorel law _ _ (integrable_sharedNearestFamilyDensity c i₀ hC)
    (fun _ ↦ real_sharedNearestFamily_mem_eq_integral c i₀ hC) hB

theorem real_sharedNearestFamilyEvent_eq_integral {I : Type*} [Countable I]
    (c : I → ℂ) (i₀ : I) (hC : Bornology.IsBounded (range c)) :
    law.real (sharedNearestFamilyEvent c i₀) = ∫ z, sharedNearestFamilyDensity c z := by
  simpa only [preimage_univ, inter_univ, setIntegral_univ] using
    real_sharedNearestFamily_mem_eq_integral_of_measurable c i₀ hC (B := univ) MeasurableSet.univ

end NHBandPoisson.PlanarPoissonSample
