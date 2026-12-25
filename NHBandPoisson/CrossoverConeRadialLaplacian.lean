module

public import NHBandPoisson.CrossoverConeWeylDenominator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Conjugating the radial Laplacian for the squared Weyl volume
produces the flat Laplacian shifted by the squared Weyl norm. -/

@[expose] public noncomputable section

open Filter Function
open scoped ContDiff Topology

namespace NHBandPoisson

theorem contDiff_crossoverConeWeylDenominator {k : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (crossoverConeWeylDenominator (k := k)) := by
  unfold crossoverConeWeylDenominator
  simp only [Matrix.det_apply', Matrix.of_apply, ← Real.exp_sum]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply Real.contDiff_exp.comp
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i)

def crossoverConeFlatLaplacian {k : ℕ} (f : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ i, deriv (deriv fun y : ℝ ↦ f (update x i y)) (x i)

def crossoverConeRadialLaplacian {k : ℕ} (f : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  (∑ i, deriv (fun y : ℝ ↦ (crossoverConeWeylDenominator (update x i y)) ^ 2 *
    deriv (fun z : ℝ ↦ f (update x i z)) y) (x i)) / (crossoverConeWeylDenominator x) ^ 2

theorem crossoverConeFlatLaplacian_congr {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    {x : Fin k → ℝ} (h : f =ᶠ[𝓝 x] g) :
    crossoverConeFlatLaplacian f x = crossoverConeFlatLaplacian g x := by
  unfold crossoverConeFlatLaplacian
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcont : Continuous (update x i) := (contDiff_update (𝕜 := ℝ) 2 x i).continuous
  have hTendsto : Tendsto (update x i) (𝓝 (x i)) (𝓝 x) := by
    simpa only [update_eq_self] using (hcont.continuousAt (x := x i)).tendsto
  exact (h.comp_tendsto hTendsto).deriv.deriv_eq

theorem crossoverConeFlatLaplacian_const_mul {k : ℕ} (c : ℝ)
    (f : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    crossoverConeFlatLaplacian (fun y ↦ c * f y) x =
      c * crossoverConeFlatLaplacian f x := by
  unfold crossoverConeFlatLaplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_const_mul_field', deriv_const_mul_field]

private theorem deriv_weylFlux {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t)
    (hg : ContDiffAt ℝ 2 g t) :
    deriv (fun y ↦ g y ^ 2 * deriv f y) t =
      g t * (deriv (deriv fun y ↦ g y * f y) t - deriv (deriv g) t * f t) := by
  have hF := hf.differentiableAt (by norm_num)
  have hG := hg.differentiableAt (by norm_num)
  have hF' := (hf.derivWithin (m := 1) le_rfl).differentiableAt_one
  have hG' := (hg.derivWithin (m := 1) le_rfl).differentiableAt_one
  have hProd : (deriv fun y ↦ g y * f y) =ᶠ[𝓝 t]
      fun y ↦ deriv g y * f y + g y * deriv f y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyF hyG
    exact deriv_fun_mul (hyG.differentiableAt (by norm_num)) (hyF.differentiableAt (by norm_num))
  have hPow : DifferentiableAt ℝ (fun y ↦ g y ^ 2) t := hG.pow 2
  have hGF : DifferentiableAt ℝ (fun y ↦ deriv g y * f y) t := hG'.mul hF
  have hFG : DifferentiableAt ℝ (fun y ↦ g y * deriv f y) t := hG.mul hF'
  rw [hProd.deriv_eq, deriv_fun_mul hPow hF', deriv_fun_pow hG 2,
    deriv_fun_add hGF hFG, deriv_fun_mul hG' hF, deriv_fun_mul hG hF']
  ring

theorem crossoverConeRadialLaplacian_eq_conjugate {k : ℕ}
    (f : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) (hf : ContDiffAt ℝ 2 f x)
    (hx : crossoverConeWeylDenominator x ≠ 0) :
    crossoverConeRadialLaplacian f x =
      crossoverConeFlatLaplacian (fun y ↦ crossoverConeWeylDenominator y * f y) x /
        crossoverConeWeylDenominator x - ginibreWeylZeroEnergy k * f x := by
  have hCoord (i : Fin k) : ContDiffAt ℝ 2 (fun y : ℝ ↦ f (update x i y)) (x i) := by
    have hf' : ContDiffAt ℝ 2 f (update x i (x i)) := by simpa only [update_eq_self] using hf
    exact hf'.comp (x i) (contDiff_update 2 x i).contDiffAt
  have hWeyl (i : Fin k) :
      ContDiffAt ℝ 2 (fun y : ℝ ↦ crossoverConeWeylDenominator (update x i y)) (x i) :=
    (contDiff_crossoverConeWeylDenominator.comp (contDiff_update 2 x i)).contDiffAt
  have hFlux (i : Fin k) := deriv_weylFlux (hCoord i) (hWeyl i)
  simp only [update_eq_self] at hFlux
  unfold crossoverConeRadialLaplacian
  simp_rw [hFlux]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    crossoverConeWeylDenominator_laplacian]
  unfold crossoverConeFlatLaplacian
  field_simp

theorem crossoverConeRadialLaplacian_eq_conjugate_of_strictMono {k : ℕ}
    (f : (Fin k → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {x : Fin k → ℝ} (hx : StrictMono x) :
    crossoverConeRadialLaplacian f x =
      crossoverConeFlatLaplacian (fun y ↦ crossoverConeWeylDenominator y * f y) x /
        crossoverConeWeylDenominator x - ginibreWeylZeroEnergy k * f x :=
  crossoverConeRadialLaplacian_eq_conjugate f x hf.contDiffAt (crossoverConeWeylDenominator_pos hx).ne'

end NHBandPoisson
