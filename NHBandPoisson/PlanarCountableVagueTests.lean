module

public import NHBandPoisson.RationalPlanarPolynomialApproximation
public import NHBandPoisson.PoissonMatchingVagueConvergence

/-! Countably many compactly supported tests approximate every
vague test with support controlled in a fixed compact disk. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported ENNReal

namespace NHBandPoisson

def planarRadiusCutoffValue (n : ℕ) (z : ℂ) : ℝ := max 0 (min 1 ((n:ℝ)+1-‖z‖))

theorem planarRadiusCutoffValue_bounds (n : ℕ) (z : ℂ) :
    planarRadiusCutoffValue n z ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem planarRadiusCutoffValue_eq_one (n : ℕ) {z : ℂ} (h : z ∈ closedBall (0:ℂ) n) :
    planarRadiusCutoffValue n z = 1 := by
  have hz : ‖z‖≤(n:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using h
  rw [planarRadiusCutoffValue,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem planarRadiusCutoffValue_eq_zero (n : ℕ) {z : ℂ} (h : z ∉ closedBall (0:ℂ) ((n:ℝ)+1)) :
    planarRadiusCutoffValue n z = 0 := by
  have hz : ¬ ‖z‖≤(n:ℝ)+1 := by simpa only [mem_closedBall,dist_zero_right] using h
  rw [planarRadiusCutoffValue,min_eq_right (by linarith only [lt_of_not_ge hz]),
    max_eq_left (by linarith only [lt_of_not_ge hz])]

def planarRadiusCutoff (n : ℕ) : C_c(ℂ,ℝ) :=
  ⟨⟨planarRadiusCutoffValue n,continuous_const.max
      (continuous_const.min (continuous_const.sub continuous_norm))⟩,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) ((n:ℝ)+1))
      (fun _ h ↦ by by_contra hz; exact h (planarRadiusCutoffValue_eq_zero n hz))⟩

def rationalPlanarVagueTest (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) : C_c(ℂ,ℝ) :=
  ⟨⟨fun z ↦ planarRadiusCutoff n z * rationalPlanarPolynomial p z,
      (planarRadiusCutoff n).continuous.mul (rationalPlanarPolynomial p).continuous⟩,
    (planarRadiusCutoff n).hasCompactSupport.mul_right⟩

theorem rationalPlanarVagueTest_one (n : ℕ) : rationalPlanarVagueTest n 1 = planarRadiusCutoff n := by
  ext z
  change planarRadiusCutoff n z * (rationalPlanarPolynomial 1) z = _
  rw [map_one,ContinuousMap.one_apply,mul_one]

theorem support_rationalPlanarVagueTest_subset (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    Function.support (rationalPlanarVagueTest n p : ℂ→ℝ) ⊆ closedBall (0:ℂ) ((n:ℝ)+1) := by
  intro z hz
  by_contra hn
  apply hz
  change planarRadiusCutoffValue n z * _ = 0
  rw [planarRadiusCutoffValue_eq_zero n hn,zero_mul]

theorem exists_rationalPlanarVagueTest_uniformApproximation (f : C_c(ℂ,ℝ)) (n : ℕ)
    (hSupp : Function.support (f : ℂ→ℝ) ⊆ closedBall (0:ℂ) n)
    {ε : ℝ} (hε : 0<ε) :
    ∃ p : MvPolynomial (Fin 2) ℚ, ∀ z, |rationalPlanarVagueTest n p z-f z|≤ε := by
  let K := closedBall (0:ℂ) ((n:ℝ)+1)
  let F : C(K,ℝ) := ⟨fun z ↦ f z.val,f.continuous.comp continuous_subtype_val⟩
  obtain ⟨p,hp⟩ := exists_rationalPlanarPolynomial_uniformApproximation (isCompact_closedBall _ _) F hε
  refine ⟨p,fun z ↦ ?_⟩
  have hFix : planarRadiusCutoffValue n z*f z=f z := by
    by_cases h : f z=0
    · rw [h,mul_zero]
    · rw [planarRadiusCutoffValue_eq_one n (hSupp h),one_mul]
  change |planarRadiusCutoffValue n z*rationalPlanarPolynomial p z-f z|≤ε
  by_cases hz : z∈K
  · have hApp : |rationalPlanarPolynomial p z-f z|≤ε := (hp ⟨z,hz⟩).le
    rw [show planarRadiusCutoffValue n z*rationalPlanarPolynomial p z-f z =
      planarRadiusCutoffValue n z*(rationalPlanarPolynomial p z-f z) by rw [mul_sub,hFix],
      abs_mul,abs_of_nonneg (planarRadiusCutoffValue_bounds n z).1]
    exact (mul_le_mul (planarRadiusCutoffValue_bounds n z).2 hApp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hf : f z=0 := by
      by_contra h
      apply hz
      exact closedBall_subset_closedBall (by linarith : (n:ℝ)≤(n:ℝ)+1) (hSupp h)
    rw [planarRadiusCutoffValue_eq_zero n hz,hf,zero_mul,sub_zero,abs_zero]
    exact hε.le

theorem measureReal_closedBall_le_testIntegral_cutoff (p : PlanarVagueMeasure) (n : ℕ) :
    p.measure.real (closedBall (0:ℂ) n) ≤ PlanarVagueMeasure.testIntegral (planarRadiusCutoff n) p := by
  rw [← integral_indicator_one measurableSet_closedBall,PlanarVagueMeasure.testIntegral]
  have hK : p.measure (closedBall (0:ℂ) (n:ℝ)) ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  apply integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const hK))
    (planarRadiusCutoff n).integrable
  intro z
  by_cases h : z∈closedBall (0:ℂ) n
  · rw [indicator_of_mem h]
    exact (planarRadiusCutoffValue_eq_one n h).symm.le
  · rw [indicator_of_notMem h]
    exact (planarRadiusCutoffValue_bounds n z).1

end NHBandPoisson
