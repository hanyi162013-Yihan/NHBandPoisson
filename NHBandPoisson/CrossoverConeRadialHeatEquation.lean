module

public import NHBandPoisson.CrossoverConeAlternantHeatEquation
public import NHBandPoisson.CrossoverConeRadialHeatFactor

/-! The candidate radial kernel with respect to the squared Weyl volume
solves the radial heat equation on the strict chamber. -/

@[expose] public noncomputable section

open Filter
open scoped ContDiff Topology

namespace NHBandPoisson

def crossoverConeRadialHeatKernel {k : ℕ} (T : ℝ) (x y : Fin k → ℝ) : ℝ :=
  (Real.exp (-T * ginibreWeylZeroEnergy k / 2) * crossoverConeGaussianAlternant T x y) /
    (((k.factorial : ℕ) : ℝ) * crossoverConeWeylDenominator x * crossoverConeWeylDenominator y)

theorem crossoverConeRadialHeatKernel_eq_radialDensity_div_volume {k : ℕ} (T : ℝ)
    (x y : Fin k → ℝ) :
    crossoverConeRadialHeatKernel T x y =
      crossoverConeWeylRadialDensity T x y / (crossoverConeWeylDenominator y) ^ 2 := by
  by_cases hy : crossoverConeWeylDenominator y = 0
  · simp [crossoverConeRadialHeatKernel, hy]
  · unfold crossoverConeRadialHeatKernel crossoverConeWeylRadialDensity
    by_cases hx : ((k.factorial : ℕ) : ℝ) * crossoverConeWeylDenominator x = 0
    · simp [hx]
    · field_simp

theorem hasDerivAt_crossoverConeRadialHeatKernel_time {k : ℕ} {T : ℝ} (hT : 0 < T)
    (x y : Fin k → ℝ) (hx : crossoverConeWeylDenominator x ≠ 0)
    (hy : crossoverConeWeylDenominator y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ crossoverConeRadialHeatKernel t x y)
      (crossoverConeRadialLaplacian (crossoverConeRadialHeatKernel T x) y / 2) T := by
  let a : ℝ := (k.factorial : ℝ) * crossoverConeWeylDenominator x
  let b (z : Fin k → ℝ) := crossoverConeWeylDenominator z
  let energy : ℝ := ginibreWeylZeroEnergy k
  let E (t : ℝ) := Real.exp (-t * energy / 2)
  let A (t : ℝ) := crossoverConeGaussianAlternant t x
  have ha : a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hx
  have hE : HasDerivAt E (E T * (-energy / 2)) T := by
    have h := ((hasDerivAt_id T).neg.mul_const energy).div_const 2
    convert h.exp using 1
    · rfl
    · simp only [E, neg_div, neg_mul, Pi.neg_apply, id_eq, one_mul]
  have hTime := (hE.mul (hasDerivAt_crossoverConeGaussianAlternant_time hT x y)).div_const
    (a * b y)
  have hSmoothA : ContDiff ℝ 2 (A T) := contDiff_crossoverConeGaussianAlternant_right T x
  have hSmoothB : ContDiff ℝ 2 b := contDiff_crossoverConeWeylDenominator
  have hSmooth : ContDiffAt ℝ 2 (crossoverConeRadialHeatKernel T x) y := by
    have hNumerator : ContDiff ℝ 2 (fun z ↦ E T * A T z) := contDiff_const.mul hSmoothA
    have hDenom : ContDiff ℝ 2 (fun z ↦ a * b z) := contDiff_const.mul hSmoothB
    exact hNumerator.contDiffAt.div hDenom.contDiffAt (mul_ne_zero ha hy)
  have hConj : (fun z ↦ b z * crossoverConeRadialHeatKernel T x z) =ᶠ[𝓝 y]
      (fun z ↦ (E T / a) * A T z) := by
    have hEventually : ∀ᶠ z in 𝓝 y, b z ≠ 0 :=
      hSmoothB.continuous.continuousAt.eventually_ne hy
    filter_upwards [hEventually] with z hz
    change b z * (E T * A T z / (a * b z)) = (E T / a) * A T z
    field_simp
  have hL := crossoverConeFlatLaplacian_congr hConj
  rw [crossoverConeFlatLaplacian_const_mul] at hL
  have hSpace := crossoverConeRadialLaplacian_eq_conjugate
    (crossoverConeRadialHeatKernel T x) y hSmooth hy
  change crossoverConeRadialLaplacian (crossoverConeRadialHeatKernel T x) y =
    crossoverConeFlatLaplacian (fun z ↦ b z * crossoverConeRadialHeatKernel T x z) y / b y -
      energy * crossoverConeRadialHeatKernel T x y at hSpace
  rw [hL] at hSpace
  change HasDerivAt (fun t : ℝ ↦ E t * A t y / (a * b y))
    (crossoverConeRadialLaplacian (crossoverConeRadialHeatKernel T x) y / 2) T
  convert hTime using 1
  rw [hSpace]
  change (_ / b y - energy * (E T * A T y / (a * b y))) / 2 =
    (E T * (-energy / 2) * A T y +
      E T * (crossoverConeFlatLaplacian (A T) y / 2)) / (a * b y)
  field_simp
  ring

theorem deriv_crossoverConeRadialHeatKernel_eq_half_laplacian {k : ℕ} {T : ℝ}
    (hT : 0 < T) {x y : Fin k → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    deriv (fun t : ℝ ↦ crossoverConeRadialHeatKernel t x y) T =
      crossoverConeRadialLaplacian (crossoverConeRadialHeatKernel T x) y / 2 :=
  (hasDerivAt_crossoverConeRadialHeatKernel_time hT x y
    (crossoverConeWeylDenominator_pos hx).ne' (crossoverConeWeylDenominator_pos hy).ne').deriv

end NHBandPoisson
