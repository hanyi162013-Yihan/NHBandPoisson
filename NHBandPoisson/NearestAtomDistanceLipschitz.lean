module

public import NHBandPoisson.NearestAtomDistanceSmallUpper
public import NHBandPoisson.PoissonNearestPairJointLaw
public import NHBandPoisson.PoissonNearestAtomDistanceMonotonicity

/-! The disagreement profile is subadditive along a line. Subdivision
removes the quadratic error and gives a global Lipschitz estimate. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem nearestAtomDistanceDisagreement_subadditive {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    nearestAtomDistanceDisagreement (r+s) ≤ nearestAtomDistanceDisagreement r + nearestAtomDistanceDisagreement s := by
  let a := (r : ℂ)
  let b := ((r+s : ℝ) : ℂ)
  let E := distinctNearestPairEvent 0 b
  let U := distinctNearestPairEvent 0 a
  let V := distinctNearestPairEvent a b
  have hSub : E ⊆ U ∪ V := by
    intro p hp
    by_cases h : nearestAtomAt 0 p = nearestAtomAt a p
    · exact Or.inr (fun hV ↦ hp (h.trans hV))
    · exact Or.inl h
  have h := (measureReal_mono (μ := law) hSub).trans (measureReal_union_le (μ := law) U V)
  have hdist (v : ℝ) (hv : 0 ≤ v) : dist (0 : ℂ) (v : ℂ) = v := by
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hv]
  have hAB : dist a b = s := by
    change dist (r : ℂ) ((r+s : ℝ) : ℂ) = s
    rw [dist_eq_norm, ← Complex.ofReal_sub, show r-(r+s) = -s by ring,
      Complex.norm_real, norm_neg, Real.norm_of_nonneg hs]
  change law.real (distinctNearestPairEvent 0 b) ≤
    law.real (distinctNearestPairEvent 0 a) + law.real (distinctNearestPairEvent a b) at h
  simp only [real_distinctNearestPairEvent_eq, hAB] at h
  rw [hdist r hr, hdist (r+s) (add_nonneg hr hs)] at h
  exact h

theorem nearestAtomDistanceDisagreement_nat_mul_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    nearestAtomDistanceDisagreement ((n : ℝ)*r) ≤ (n : ℝ)*nearestAtomDistanceDisagreement r := by
  induction n with
  | zero => simp [nearestAtomDistanceDisagreement, nearestAtomDistanceProbability_zero]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact (nearestAtomDistanceDisagreement_subadditive (by positivity) hr).trans (add_le_add ih le_rfl)

theorem nearestAtomDistanceDisagreement_le_two_pi_mul {r : ℝ} (hr : 0 ≤ r) :
    nearestAtomDistanceDisagreement r ≤ 2*Real.pi*r := by
  have hLim : Tendsto (fun n : ℕ ↦ 2*Real.pi*r + (4*Real.pi*r^2)/(n : ℝ)) atTop
      (𝓝 (2*Real.pi*r)) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (4*Real.pi*r^2)).const_add (2*Real.pi*r)
  apply ge_of_tendsto hLim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn₀ : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.pos_of_ne_zero (by omega : n ≠ 0))
  have hS : 0 ≤ r/(n : ℝ) := by positivity
  calc
    nearestAtomDistanceDisagreement r = nearestAtomDistanceDisagreement ((n : ℝ)*(r/(n : ℝ))) := by
      congr 1
      field_simp [hn₀]
    _ ≤ (n : ℝ)*nearestAtomDistanceDisagreement (r/(n : ℝ)) :=
      nearestAtomDistanceDisagreement_nat_mul_le hS n
    _ ≤ (n : ℝ)*(2*Real.pi*(r/(n : ℝ)) + 4*Real.pi*(r/(n : ℝ))^2) :=
      mul_le_mul_of_nonneg_left (nearestAtomDistanceDisagreement_le hS) (Nat.cast_nonneg n)
    _ = 2*Real.pi*r + (4*Real.pi*r^2)/(n : ℝ) := by field_simp [hn₀]

theorem abs_nearestAtomDistanceProbability_sub_le_disagreement {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |nearestAtomDistanceProbability r - nearestAtomDistanceProbability s| ≤ nearestAtomDistanceDisagreement |r-s| := by
  wlog hrs : r ≤ s generalizing r s
  · rw [abs_sub_comm (nearestAtomDistanceProbability r), abs_sub_comm r]
    exact this hs hr (le_of_not_ge hrs)
  have hMono : nearestAtomDistanceProbability s ≤ nearestAtomDistanceProbability r :=
    nearestAtomDistanceProbability_antitoneOn hr hs hrs
  rw [abs_of_nonneg (sub_nonneg.mpr hMono), abs_sub_comm r s, abs_of_nonneg (sub_nonneg.mpr hrs)]
  have h := nearestAtomDistanceDisagreement_subadditive hr (sub_nonneg.mpr hrs)
  rw [show r+(s-r) = s by ring] at h
  change 1 - nearestAtomDistanceProbability s ≤ 1 - nearestAtomDistanceProbability r +
    nearestAtomDistanceDisagreement (s-r) at h
  linarith only [h]

theorem abs_nearestAtomDistanceProbability_sub_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |nearestAtomDistanceProbability r - nearestAtomDistanceProbability s| ≤ 2*Real.pi*|r-s| :=
  (abs_nearestAtomDistanceProbability_sub_le_disagreement hr hs).trans
    (nearestAtomDistanceDisagreement_le_two_pi_mul (abs_nonneg _))

end NHBandPoisson.PlanarPoissonSample
