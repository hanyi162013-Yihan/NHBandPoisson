module

public import NHBandPoisson.OpenPathCompensatedEnergy
public import NHBandPoisson.OpenPathFlatPrecision
public import Mathlib.Analysis.Calculus.Taylor

/-! At a fixed chain length the compensated energy has the exact open
Hessian as its pointwise square-root-width limit. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

private theorem contDiff_ratioEnergy_comp {D : ℝ → ℝ} (q : ℝ) (hD : ContDiff ℝ 2 D)
    (hpos : ∀ t, 0 < D t) : ContDiff ℝ 2 (ratioEnergy q ∘ D) := by
  have hlog := (hD.div_const 3).log (fun t ↦ div_ne_zero (hpos t).ne' (by norm_num))
  have hrec : ContDiff ℝ 2 (fun t ↦ (D t)⁻¹) := hD.inv (fun t ↦ (hpos t).ne')
  have hSub : ContDiff ℝ 2 (fun t ↦ 3 * (D t)⁻¹ - 1) :=
    (contDiff_const.mul hrec).sub contDiff_const
  have hC : ContDiff ℝ 2 (fun _ : ℝ ↦ q) := contDiff_const
  have h := hlog.add (hC.mul hSub)
  convert h using 1
  funext t
  simp only [Function.comp_apply, ratioEnergy, div_eq_mul_inv]

theorem contDiff_openPathFlatLineEnergy (q r : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ContDiff ℝ 2 (openPathFlatLineEnergy q r x) := by
  have hE (p u : ℝ) : ContDiff ℝ 2 (openPathEndpointEnergy p u) := by
    have hD : ContDiff ℝ 2 (fun t : ℝ ↦ 1 + Real.exp (t * u)) := by fun_prop
    exact contDiff_ratioEnergy_comp p hD fun t ↦ by positivity
  have hI (u v : ℝ) : ContDiff ℝ 2 (openPathInteriorEnergy q u v) := by
    have hD : ContDiff ℝ 2 (fun t : ℝ ↦ neighborhoodRatio (t * u) (t * v)) := by
      unfold neighborhoodRatio
      fun_prop
    exact contDiff_ratioEnergy_comp q hD fun t ↦ neighborhoodRatio_pos _ _
  have hU : ContDiff ℝ 2 (fun t : ℝ ↦ ∑ j : Fin n, openPathInteriorEnergy q (x j.castSucc) (x j.succ) t) :=
    ContDiff.sum fun j _ ↦ hI (x j.castSucc) (x j.succ)
  rw [funext (openPathFlatLineEnergy_eq q r x)]
  exact (hE q (x 0)).add (hU.add (hE r (-x (Fin.last n))))

theorem openPathCompensatedEnergy_scaled_eq {n : ℕ} (q r : ℝ) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    openPathCompensatedEnergy q r (fun i ↦ t * x i) =
      openPathFlatLineEnergy q r x t - openPathFlatLineEnergy q r x 0 -
        t * deriv (openPathFlatLineEnergy q r x) 0 := by
  have h₁ : openPathFlatLineEnergy q r (fun i ↦ t * x i) 1 = openPathFlatLineEnergy q r x t := by
    simp only [openPathFlatLineEnergy, one_mul]
  have h₀ : openPathFlatLineEnergy q r (fun i ↦ t * x i) 0 = openPathFlatLineEnergy q r x 0 := by
    simp only [openPathFlatLineEnergy, zero_mul]
  rw [openPathCompensatedEnergy, h₁, h₀, (hasDerivAt_openPathFlatLineEnergy q r x).deriv]
  ring

theorem tendsto_scaled_openPathCompensatedEnergy (q r : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (W : ℕ → ℝ) (hW : ∀ k, 0 < W k) (hWidth : Tendsto W atTop atTop) :
    Tendsto (fun k ↦ W k * openPathCompensatedEnergy q r (fun i ↦ (Real.sqrt (W k))⁻¹ * x i))
      atTop (𝓝 ((x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2)) := by
  let F := openPathFlatLineEnergy q r x
  let A := x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)
  let t (k : ℕ) := (Real.sqrt (W k))⁻¹
  have hF : ContDiff ℝ 2 F := contDiff_openPathFlatLineEnergy q r x
  have hTwo : iteratedDeriv 2 F 0 = A := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_openPathFlatLineEnergy_precision q r x).deriv
  have hTaylor (s : ℝ) :
      taylorWithinEval F 2 univ 0 s = F 0 + s * deriv F 0 + s ^ 2 * A / 2 := by
    rw [taylorWithinEval_succ F 1 univ 0 s, taylorWithinEval_succ F 0 univ 0 s, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_one, hTwo, smul_eq_mul]
    ring
  have hT : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)
  have hR : Tendsto (fun s ↦ (F s - taylorWithinEval F 2 univ 0 s) / s ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [nhdsWithin_univ, sub_zero] using
      Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ)) hF.contDiffOn
  have hLim : Tendsto (fun k ↦ (F (t k) - taylorWithinEval F 2 univ 0 (t k)) / (t k) ^ 2 + A / 2)
      atTop (𝓝 (A / 2)) := by
    simpa only [zero_add, Function.comp_apply] using (hR.comp hT).add_const (A / 2)
  refine hLim.congr fun k ↦ ?_
  have hPow : (t k) ^ 2 = (W k)⁻¹ := by
    unfold t
    rw [inv_pow, Real.sq_sqrt (hW k).le]
  have hE := openPathCompensatedEnergy_scaled_eq q r x (t k)
  change _ = W k * openPathCompensatedEnergy q r (fun i ↦ t k * x i)
  rw [hE, hTaylor, div_eq_mul_inv, hPow, inv_inv]
  field_simp [(hW k).ne']
  ring

end NHBandPoisson
