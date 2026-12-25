module

public import NHBandPoisson.GinibreProductExponentialOpenChart
public import NHBandPoisson.GinibreHaarGaussianStep
public import NHBandPoisson.CrossoverCompactHeatGaussianDensity

/-! Small angular energy implies membership in the chosen Haar
exponential chart. The Frobenius coordinates of the chart are bounded
by its radius with a constant independent of the ring. -/

@[expose] public noncomputable section

open Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => (Fin k × Fin k → ℝ)

theorem exists_ginibreAngularStepEnergy_sublevel_subset_exp_ball (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : U[k], ginibreAngularStepEnergy u < ε →
      u ∈ ginibreHermitianCoordinateExp '' Metric.ball (0 : V[k]) r := by
  obtain ⟨s,A,hs,hA,hOne,hLog,_,hLeft,hRight⟩ := exists_ginibreHermitianCoordinateExp_open_chart k
  let L := @ginibreHermitianCoordinateLog k
  have hL₀ : L (1 : U[k]) = 0 := by
    have h := hLeft (Metric.mem_ball_self hs : (0 : V[k]) ∈ Metric.ball 0 s)
    change L (ginibreHermitianCoordinateExp (0 : V[k])) = 0 at h
    simpa only [ginibreHermitianCoordinateExp_zero] using h
  have hL : ContinuousAt L (1 : U[k]) := (hLog _ hOne).continuousAt (hA.mem_nhds hOne)
  have hAs : ∀ᶠ u : U[k] in 𝓝 1, u ∈ A := hA.mem_nhds hOne
  have hLogNear : ∀ᶠ u : U[k] in 𝓝 1, L u ∈ Metric.ball (0 : V[k]) r := by
    apply hL.eventually
    rw [hL₀]
    exact Metric.ball_mem_nhds _ hr
  have hNear := hAs.and hLogNear
  obtain ⟨q,hq,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨q^2, sq_pos_of_pos hq, ?_⟩
  intro u hu
  have hNorm : ‖u.val - (1 : Matrix (Fin k) (Fin k) ℂ)‖ < q :=
    (sq_lt_sq₀ (norm_nonneg _) hq.le).mp ((sq_norm_le_ginibreHilbertSchmidtSq _).trans_lt hu)
  have hu' : u ∈ Metric.ball (1 : U[k]) q := by
    change dist u.val (1 : Matrix (Fin k) (Fin k) ℂ) < q
    rwa [dist_eq_norm]
  obtain ⟨hU, hCoord⟩ := hBall u hu'
  exact ⟨L u, hCoord, hRight hU⟩

theorem abs_le_of_crossoverCompactHeatCoordinates_one_mem_ball (k : ℕ) (x : V[k]) {r : ℝ}
    (hr : 0 ≤ r) (hx : crossoverCompactHeatCoordinates 1 x ∈ Metric.ball (0 : V[k]) r)
    (p : Fin k × Fin k) : |x p| ≤ Real.sqrt 2 * r := by
  have hNorm : ‖crossoverCompactHeatCoordinates 1 x‖ ≤ r := by
    have h : ‖crossoverCompactHeatCoordinates 1 x‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact h.le
  have h := (pi_norm_le_iff_of_nonneg hr).mp hNorm p
  simp only [crossoverCompactHeatCoordinates, Real.sqrt_one, one_mul, Real.norm_eq_abs, abs_mul] at h
  unfold crossoverCompactFrobeniusWeight at h
  split_ifs at h with hp
  · rw [abs_one, one_mul] at h
    have hS : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact h.trans (le_mul_of_one_le_left hr hS)
  · have hS : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [abs_inv, abs_of_pos hS, inv_mul_eq_div] at h
    exact ((div_le_iff₀ hS).mp h).trans_eq (mul_comm _ _)

theorem exists_measurable_crossoverCompactFrobeniusChartReadout (k : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ L : U[k] → V[k], Measurable L ∧
      ∀ x : V[k], crossoverCompactHeatCoordinates 1 x ∈ Metric.ball (0 : V[k]) s →
        L (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 x)) = x := by
  obtain ⟨s,A,hs,hOpen,_,hRaw,hMap,hLeft,_⟩ := exists_ginibreHermitianCoordinateExp_open_chart k
  classical
  let r := @ginibreHermitianCoordinateLog k
  let R := A.indicator r
  have hR : Measurable R := hRaw.measurable_piecewise continuous_zero.continuousOn hOpen.measurableSet
  let L (u : U[k]) (p : Fin k × Fin k) := R u p / crossoverCompactFrobeniusWeight p
  have hL : Measurable L := measurable_pi_iff.mpr fun p => ((measurable_pi_apply p).comp hR).div_const _
  refine ⟨s,hs,L,hL,?_⟩
  intro x hx
  have hA' := hMap hx
  have h := hLeft hx
  funext p
  change (R (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 x))) p /
      crossoverCompactFrobeniusWeight p = x p
  rw [show R (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 x)) =
    r (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 x)) from indicator_of_mem hA' _]
  change r (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 x)) =
    crossoverCompactHeatCoordinates 1 x at h
  rw [h]
  have hw : crossoverCompactFrobeniusWeight p ≠ 0 := by unfold crossoverCompactFrobeniusWeight; split_ifs <;> positivity
  simp only [crossoverCompactHeatCoordinates, Real.sqrt_one, one_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hw]

theorem ginibreHermitianCoordinateExp_crossoverCompactHeatCoordinates_one_val
    (k : ℕ) (x : V[k]) :
    (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 x)).val =
      ginibreMatrixExponential (Complex.I • crossoverCompactFrobeniusCoordinates k x) := by
  have hC : crossoverCompactHeatCoordinates 1 x = fun p => crossoverCompactFrobeniusWeight p * x p := by
    funext p
    simp only [crossoverCompactHeatCoordinates, Real.sqrt_one, one_mul]
  rw [ginibreHermitianCoordinateExp_val, ginibreCoordinateImaginaryMatrix_apply,
    ginibreHermitianCoordinateMap_apply, crossoverCompactFrobeniusCoordinates_apply]
  rw [hC]

end NHBandPoisson
