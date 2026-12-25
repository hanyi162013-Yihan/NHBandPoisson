module

public import NHBandPoisson.OpenPathCompensatedSqrtLogWidth
public import NHBandPoisson.OpenPathFlatEndpointSecondMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Endpoint exponential weights are special cases of the open path log tilt. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def openPathEndpointLogTilt {n : ℕ} (t : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  t * ∑ i, y i

def scaledOpenPathEndpoint {n : ℕ} (W : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (Real.sqrt W)⁻¹ * ∑ i, x i

theorem measurable_openPathEndpointLogTilt (n : ℕ) (t : ℝ) :
    Measurable (openPathEndpointLogTilt (n := n) t) := by
  unfold openPathEndpointLogTilt
  fun_prop

theorem abs_openPathEndpointLogTilt_sub_zero_le {n : ℕ} (t : ℝ) (y : Fin (n + 1) → ℝ) :
    |openPathEndpointLogTilt t y - openPathEndpointLogTilt (n := n) t 0| ≤ |t| * ∑ i, |y i| := by
  simp only [openPathEndpointLogTilt, Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero, abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)

theorem scaledOpenPathCompensatedDensity_endpointTilt {n : ℕ} (q r W t : ℝ) (x : Fin (n + 1) → ℝ) :
    scaledOpenPathCompensatedDensity q r W (openPathEndpointLogTilt t) x =
      scaledOpenPathCompensatedDensity q r W (fun _ ↦ 0) x * Real.exp (t * scaledOpenPathEndpoint W x) := by
  unfold scaledOpenPathCompensatedDensity openPathEndpointLogTilt scaledOpenPathEndpoint
  simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero, add_zero, ← Finset.mul_sum, Real.exp_add]

theorem scaledOpenPathCompensatedDensity_add_endpointTilt {n : ℕ} (q r W t : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    scaledOpenPathCompensatedDensity q r W (fun y ↦ H y + openPathEndpointLogTilt t y) x =
      scaledOpenPathCompensatedDensity q r W H x * Real.exp (t * scaledOpenPathEndpoint W x) := by
  unfold scaledOpenPathCompensatedDensity openPathEndpointLogTilt scaledOpenPathEndpoint
  simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero, ← Finset.mul_sum]
  rw [← Real.exp_add]
  congr 1
  ring

theorem sq_le_two_mul_exp_add_exp_neg (u : ℝ) : u ^ 2 ≤ 2 * (Real.exp u + Real.exp (-u)) := by
  rcases le_total 0 u with h | h
  · linarith only [h, Real.quadratic_le_exp_of_nonneg h, Real.exp_pos (-u)]
  · have h' : 0 ≤ -u := neg_nonneg.mpr h
    have h := Real.quadratic_le_exp_of_nonneg h'
    rw [neg_sq] at h
    linarith only [h, h', Real.exp_pos u]

theorem scaledOpenPathCompensatedDensity_mul_endpoint_cosh_sub_one {n : ℕ} (q r W t : ℝ)
    (x : Fin (n + 1) → ℝ) :
    scaledOpenPathCompensatedDensity q r W (fun _ ↦ 0) x * (Real.cosh (t * scaledOpenPathEndpoint W x) - 1) =
      (scaledOpenPathCompensatedDensity q r W (openPathEndpointLogTilt t) x +
        scaledOpenPathCompensatedDensity q r W (openPathEndpointLogTilt (-t)) x) / 2 -
          scaledOpenPathCompensatedDensity q r W (fun _ ↦ 0) x := by
  rw [scaledOpenPathCompensatedDensity_endpointTilt, scaledOpenPathCompensatedDensity_endpointTilt,
    Real.cosh_eq, neg_mul]
  ring

theorem sq_scaledOpenPathEndpoint_eq {n : ℕ} {W : ℝ} (hW : 0 < W) (x : Fin (n + 1) → ℝ) :
    scaledOpenPathEndpoint W x ^ 2 = (((n + 1 : ℕ) : ℝ) / W) * openPathScaledEndpointSquare x := by
  unfold scaledOpenPathEndpoint openPathScaledEndpointSquare
  rw [mul_pow, inv_pow, Real.sq_sqrt hW.le]
  have h : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [h, hW.ne']

theorem abs_scaledOpenPathEndpoint_le_of_mem_cube {n : ℕ} {W R : ℝ} (hW : 0 < W)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n (Real.sqrt W * R)) :
    |scaledOpenPathEndpoint W x| ≤ ((n + 1 : ℕ) : ℝ) * R := by
  unfold scaledOpenPathEndpoint
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, |(Real.sqrt W)⁻¹ * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (n + 1), R := Finset.sum_le_sum fun i _ ↦ scaled_coords_abs_le_of_mem_cube hW hx i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem eventually_integrable_scaledOpenPathCompensatedDensity_endpointTilt
    {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop) (t : ℝ) :
    ∀ᶠ n in atTop, Integrable (scaledOpenPathCompensatedDensity q r (W n) (openPathEndpointLogTilt (n := k n) t)) := by
  have hC := openPathCoercivityConstant_pos hq'
  filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)).eventually_ge_atTop |t|]
    with n hGap
  exact integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' (hW n) hGap
    (measurable_openPathEndpointLogTilt (k n) t) (abs_openPathEndpointLogTilt_sub_zero_le t)

end NHBandPoisson
