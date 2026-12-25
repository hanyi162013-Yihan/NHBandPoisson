module

public import NHBandPoisson.CrossoverSourceCompactEquivariantBlockMean
public import NHBandPoisson.CrossoverSourceCompactAbsoluteTightness
public import NHBandPoisson.GinibreBandedInverse
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! An equivariant matrix test of any fixed finite block loses its
exact scalar mean against a traceless source after path conjugation. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 4500000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactEquivariantTraceZero_gt
    (k N : ℕ) {T : ℝ} (hT : 0 < T)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (F : ℕ → (Fin (N + 1) → G[k]) → M[k]) (hF : ∀ j, Measurable (F j))
    (hEq : ∀ j (w : G[k]) x, F j (fun i ↦ w * x i * w⁻¹) = w.val * F j x * w.valᴴ)
    (u : ∀ j, (Fin (l j + 1) → G[k]) → C(unitInterval, M[k]))
    (p : ∀ j, Fin (l j + 1) → unitInterval)
    (hu : ∀ j x i, IsUnit (u j x (p j i)))
    (hPath : ∀ q > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      (∀ v ∈ K, ∀ y, IsUnit (v y)) ∧ ∀ᶠ j in atTop,
        (ginibreSpectralHeatBridge k (t j) (l j)).real {x | u j x ∉ K} ≤ q)
    (D : M[k]) (hD : D.trace = 0) {B₀ : ℝ} :
    let η j := H[k].withDensity (ginibreSpectralHeatKernel k (t j))
    let P j := Measure.pi (fun _ : Fin (N + 1) ↦ η j)
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let f (a b : Fin k) (r : Fin 2) (j : ℕ) (x : Fin (N + 1) → G[k]) :=
      crossoverSourceComplexReadout r (F j x a b)
    let Y j (x : Fin (l j + 1) → G[k]) := ∑ i : Fin (l j + 1),
      u j x (p j i) * (if h : N + 1 ≤ l j + 1 then
        t j • F j (x ∘ ginibreCyclicWindowIndex h i) else 0) * (u j x (p j i))⁻¹
    (∀ᶠ j in atTop, ∀ a b r, MemLp (f a b r j) 2 (P j) ∧ variance (f a b r j) (P j) ≤ B₀) →
    ∀ a > 0, Tendsto (fun j ↦ (ν j).real {x | a < ‖(D * Y j x).trace‖}) atTop (𝓝 0) := by
  intro η P ν f Y hLp
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  let : ∀ j, IsProbabilityMeasure (η j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatStep k (t j) (ht j)
  let M (j : ℕ) := Matrix.of (fun a b ↦ (⟨∫ x, f a b 0 j x ∂P j, ∫ x, f a b 1 j x ∂P j⟩ : ℂ))
  let X j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) := if h : N + 1 ≤ l j + 1 then
    t j • (F j (x ∘ ginibreCyclicWindowIndex h i) - M j) else 0
  let V j (x : Fin (l j + 1) → G[k]) := ∑ i : Fin (l j + 1),
    u j x (p j i) * X j x i * (u j x (p j i))⁻¹
  have hScale : Tendsto (fun j ↦ (l j + 1 : ℝ) * (t j)^2) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, ← pow_two] using hTime.mul ht₀
  have hCen : ∀ᶠ j in atTop, ∃ c : ℂ, M j = c • (1 : M[k]) := by
    filter_upwards [hLp] with j hj
    have hI : Integrable (fun x a b ↦ F j x a b) (P j) := by
      apply Integrable.of_eval
      intro a
      apply Integrable.of_eval
      intro b
      have hre := (hj a b 0).1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have him := (hj a b 1).1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hr : Integrable (fun x ↦ (F j x a b).re) (P j) := by
        simpa [f, crossoverSourceComplexReadout] using hre
      have hi : Integrable (fun x ↦ (F j x a b).im) (P j) := by
        simpa [f, crossoverSourceComplexReadout] using him
      have hDecomp : (fun x : Fin (N + 1) → G[k] ↦ F j x a b) =
          (fun x ↦ ((F j x a b).re : ℂ) + Complex.I * ((F j x a b).im : ℂ)) := by
        funext x
        exact (Complex.re_add_im (F j x a b)).symm.trans (by rw [mul_comm])
      rw [hDecomp]
      exact hr.ofReal.add (hi.ofReal.const_mul _)
    simpa [M, P, f, crossoverSourceComplexReadout] using
      exists_eq_smul_one_crossoverSourceCompact_equivariantBlockMean (ht j) (F j) (hEq j) hI
  have hAbsScale : ∀ᶠ j in atTop, (l j + 1 : ℝ) * |t j| ≤ 2 * T :=
    (hTime.eventually_le_const (show T < 2 * T by linarith)).mono fun j hj ↦ by
      simpa only [abs_of_pos (ht j)] using hj
  have hAbs := crossoverSourceCompact_blocks_absolute_tight k N l t t ht hT hTime hl
    (show 0 ≤ 2 * T by positivity) hAbsScale F hF hLp
  have hConv : ∀ a > 0, Tendsto (fun j ↦ (ν j).real {x | a < ‖V j x‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverSourceCompact_conjugated_blocks_gt k N l t t ht hT hTime hl
      hScale F hF u p hLp hAbs hPath
  intro a ha
  let B := (k : ℝ) * ‖D‖ + 1
  have hB : 0 < B := by unfold B; positivity
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hConv (a / B) (div_pos ha hB))
  filter_upwards [hCen, hl.eventually_ge_atTop N] with j hJ hj
  have hFit : N + 1 ≤ l j + 1 := by omega
  obtain ⟨c, hc⟩ := hJ
  refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
  have hTrace : (D * V j x).trace = (D * Y j x).trace := by
    simp only [V, Y, X, dite_eq_left hFit, Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    let U := u j x (p j i)
    let S := F j (x ∘ ginibreCyclicWindowIndex hFit i)
    have hU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp (hu j x i)
    have hScalar : (D * (U * (t j • M j) * U⁻¹)).trace = 0 := by
      simp only [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hU,
        Matrix.trace_smul, hD, smul_zero]
    change (D * (U * (t j • (S - M j)) * U⁻¹)).trace = (D * (U * (t j • S) * U⁻¹)).trace
    simp only [smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, hScalar, sub_zero]
  have hNorm : ‖(D * V j x).trace‖ ≤ B * ‖V j x‖ := by
    have hTr (A : M[k]) : ‖A.trace‖ ≤ (k : ℝ) * ‖A‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun i _ ↦ norm_entry_le_ginibreL2OperatorNorm A i i)).trans_eq
        (by simp [nsmul_eq_mul])
    refine (hTr _).trans ?_
    have hP := mul_le_mul_of_nonneg_left (norm_mul_le D (V j x)) (Nat.cast_nonneg k)
    exact hP.trans ((by ring : (k : ℝ) * (‖D‖ * ‖V j x‖) =
      ((k : ℝ) * ‖D‖) * ‖V j x‖).le.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  have hSmall : a < B * ‖V j x‖ := (show a < ‖(D * Y j x).trace‖ from hx).trans_le (hTrace ▸ hNorm)
  exact (div_lt_iff₀ hB).mpr (by simpa only [mul_comm B] using hSmall)

end NHBandPoisson
