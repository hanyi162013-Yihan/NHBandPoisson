module

public import NHBandPoisson.PoissonNearestAtomIsometry
public import NHBandPoisson.PoissonMovingRadialRankStability
public import Mathlib.Analysis.Complex.Isometry

/-! The probability of a shared nearest atom depends only on the
separation. The distance profile is continuous and decays at infinity. -/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

set_option maxHeartbeats 600000

namespace NHBandPoisson.PlanarPoissonSample

theorem nearestAtomAt_eq_probability_eq_of_distance (a b : ℂ) :
    law.real {p | nearestAtomAt a p = nearestAtomAt b p} =
      law.real {p | nearestAtomAt 0 p = nearestAtomAt (dist a b : ℂ) p} := by
  let S (x : ℂ) := x - a
  have hS : Isometry S := Isometry.of_dist_eq fun x y ↦ by
    change dist (x - a) (y - a) = dist x y
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  have hMP : MeasurePreserving S volume volume := by
    refine ⟨measurable_id.sub_const a, ?_⟩
    simpa only [S, sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℂ) (-a)
  have h := nearestAtomAt_eq_probability_isometry (Homeomorph.subRight a).isProperMap hS hMP a b
  change law.real {p | nearestAtomAt (a - a) p = nearestAtomAt (b - a) p} = _ at h
  rw [sub_self] at h
  rw [← h]
  let z := b - a
  have hDist : dist a b = ‖z‖ := by rw [dist_comm, dist_eq_norm]
  rw [hDist]
  by_cases hz : z = 0
  · change law.real {p | nearestAtomAt 0 p = nearestAtomAt z p} =
      law.real {p | nearestAtomAt 0 p = nearestAtomAt (‖z‖ : ℂ) p}
    simp [hz]
  · let φ : Circle := ⟨(‖z‖ : ℂ) / z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)])⟩
    have hRot : rotation φ z = (‖z‖ : ℂ) := div_mul_cancel₀ _ hz
    have hR := nearestAtomAt_eq_probability_isometry (rotation φ).toHomeomorph.isProperMap
      (rotation φ).isometry (rotation φ).measurePreserving 0 z
    change law.real {p | nearestAtomAt (rotation φ 0) p = nearestAtomAt (rotation φ z) p} = _ at hR
    rw [map_zero, hRot] at hR
    exact hR.symm

def nearestAtomDistanceProbability (r : ℝ) : ℝ :=
  law.real {p | nearestAtomAt 0 p = nearestAtomAt (r : ℂ) p}

theorem continuous_nearestAtomDistanceProbability : Continuous nearestAtomDistanceProbability := by
  apply continuous_iff_seqContinuous.mpr
  intro u r hu
  have hReal : Tendsto (fun n ↦ (u n : ℂ)) atTop (𝓝 (r : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hu
  exact tendsto_nearestAtomAt_eq_probability_of_tendsto (c := fun _ ↦ (0 : ℂ))
    (a := 0) tendsto_const_nhds hReal

theorem nearestAtomDistanceProbability_zero : nearestAtomDistanceProbability 0 = 1 := by
  unfold nearestAtomDistanceProbability
  have h : {p : State | nearestAtomAt 0 p = nearestAtomAt ((0 : ℝ) : ℂ) p} = univ := by
    rw [Complex.ofReal_zero]
    ext p
    exact iff_of_true rfl (mem_univ p)
  rw [h, probReal_univ]

theorem nearestAtomDistanceProbability_pos (r : ℝ) : 0 < nearestAtomDistanceProbability r := by
  apply lt_of_lt_of_le _ (nearestAtomAt_eq_probability_lower 0 (r : ℂ) (r := 1) zero_lt_one)
  positivity

theorem nearestAtomDistanceProbability_lt_one {r : ℝ} (hr : r ≠ 0) :
    nearestAtomDistanceProbability r < 1 := by
  have hNe : (0 : ℂ) ≠ (r : ℂ) := fun h ↦ hr (Complex.ofReal_injective (by simpa using h.symm))
  have hD := dist_pos.mpr hNe
  have hExp : Real.exp (-(Real.pi * (dist (0 : ℂ) (r : ℂ) / 3)^2)) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact neg_lt_zero.mpr (mul_pos Real.pi_pos (sq_pos_of_pos (div_pos hD (by norm_num))))
  exact (nearestAtomAt_eq_probability_upper 0 (r : ℂ) hNe).trans_lt
    (sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr hExp)))

theorem tendsto_nearestAtomDistanceProbability_zero_atTop :
    Tendsto nearestAtomDistanceProbability atTop (𝓝 0) := by
  apply tendsto_of_seq_tendsto
  intro r h
  have hSep : Tendsto (fun n ↦ dist (0 : ℂ) (r n : ℂ)) atTop atTop := by
    apply h.congr'
    filter_upwards [h.eventually_ge_atTop 0] with n hn
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hn]
  exact tendsto_nearestAtomAt_eq_probability_zero_of_separation hSep

end NHBandPoisson.PlanarPoissonSample
