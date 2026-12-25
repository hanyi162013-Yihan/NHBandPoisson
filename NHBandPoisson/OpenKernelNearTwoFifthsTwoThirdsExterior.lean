module

public import NHBandPoisson.OpenKernelNearTwoFifthsTwoThirdsFarTail

/-! The wider shells meet the far-tail estimate at the sixth-root cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_tail_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathTwelfthRootCutoff (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ,
      openKernelTwoThirdsCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x) /
        Z n / p n) atTop (𝓝 0) := by
  intro W T Z p
  let V (n : ℕ) := T n ^ 2
  let c (n : ℕ) := openKernelTwoThirdsCenter (m n) (w n) (z n)
  let f (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
  let A (n : ℕ) := openPathIncrementCube (m n) (T n)
  let U (n : ℕ) := openPathIncrementCube (m n) (V n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hTV (n : ℕ) : T n ≤ V n :=
    le_self_pow₀ (one_le_openPathTwelfthRootCutoff (hW n)) (by norm_num)
  have hFar := (integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_far_tail_of_twoThirdsWidth
    m w hw z hScale hB hRadius 0 le_rfl).2
  have hFar' : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x) / Z n / p n) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hFar
  have hMedium := tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_medium_tail_of_twoThirdsWidth
    m w hw z hScale hB hRadius
  have h := hMedium.add hFar'
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  have hU := measurableSet_openPathIncrementCube (m n) (V n)
  have hSub : A n ⊆ U n := fun x hx ↦
    mem_openPathIncrementCube.mpr fun i ↦ (mem_openPathIncrementCube.mp hx i).trans (hTV n)
  have hI : Integrable (f n) := (integrable_scaledOpenKernelHomogeneousDensity _ _).const_mul _
  change ((∫ x in U n ∩ (A n)ᶜ, f n x) / Z n / p n) + (∫ x in (U n)ᶜ, f n x) / Z n / p n =
    (∫ x in (A n)ᶜ, f n x) / Z n / p n
  rw [← integral_add_compl (μ := volume.restrict (A n)ᶜ) hU hI.integrableOn,
    Measure.restrict_restrict hU, Measure.restrict_restrict hU.compl,
    inter_eq_left.mpr (compl_subset_compl.mpr hSub), add_div, add_div]

end NHBandPoisson
