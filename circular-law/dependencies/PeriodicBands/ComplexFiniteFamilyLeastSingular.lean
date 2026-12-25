module

public import PeriodicBands.ComplexLeastSingularExplicit
public import PeriodicBands.LeastSingularFailureRate
public import PeriodicBands.LeastSingularPolynomialScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Lemma C.10: the original-law least singular value estimate (C.29)

Sparse support distances replace the net argument. For deformation norm
bounded by w^A with a natural exponent, the explicit exponent 2*A+8
suffices. Every fixed real polynomial bound is covered by domination.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem finite_family_complex_least_singular_nat_polynomial
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ‖D‖ ≤ ((n + 1 : ℕ) : ℝ) ^ A →
      (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | matrixSingularValues (complexRectangularNoise θ x + D) n <
          1 / ((n + 1 : ℕ) : ℝ) ^ (2 * A + 8)} ≤
        min 1 (K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ))) := by
  obtain ⟨a, c, C, ha, hc, hC, hTail⟩ := finite_family_complex_least_singular_explicit laws hell hL
  let K := leastSingularRateConstant a (L ^ 2) C
  have hK : 0 < K := by dsimp only [K, leastSingularRateConstant]; positivity
  refine ⟨K, hK, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (least_singular_polynomial_cutoff_eventually ha hc A)
  filter_upwards [hTail, eventually_ge_atTop N] with n hTail hn
  intro tags θ hθ D hD
  have hw : 0 < n + 1 := by omega
  have hCut := hN (n + 1) (by omega)
  let γ := a / (2 * Real.sqrt (n + 1 : ℕ))
  let β := sparseNormalScale (n + 1) γ (((n + 1 : ℕ) : ℝ) ^ A + ((n + 1 : ℕ) : ℝ) ^ 2)
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  have hRaw := hTail tags θ hθ (((n + 1 : ℕ) : ℝ) ^ A) (by positivity) D hD
  apply le_min (measureReal_le_one (μ := ν))
  have hSub : {x : Fin (n + 1) → Fin (n + 1) → ℂ |
      matrixSingularValues (complexRectangularNoise θ x + D) n < 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * A + 8)} ⊆
    {x | matrixSingularValues (complexRectangularNoise θ x + D) n <
      min (γ / 2) (β * (c * β / Real.sqrt (n + 1 : ℕ)))} := by
    intro x hx
    exact lt_of_lt_of_le hx hCut
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply hRaw.trans
  exact least_singular_averaged_failure_rate ha (sq_nonneg L) hC.le hw

theorem finite_family_complex_least_singular_polynomial
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℝ) :
    ∃ B : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ‖D‖ ≤ ((n + 1 : ℕ) : ℝ) ^ A →
      (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | matrixSingularValues (complexRectangularNoise θ x + D) n <
          1 / ((n + 1 : ℕ) : ℝ) ^ B} ≤
        min 1 (K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ))) := by
  obtain ⟨A', hA'⟩ := exists_nat_ge A
  obtain ⟨K, hK, hTail⟩ := finite_family_complex_least_singular_nat_polynomial laws hell hL A'
  refine ⟨2 * A' + 8, K, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ D hD
  apply hTail tags θ hθ D
  apply hD.trans
  have hBase : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hPow := Real.rpow_le_rpow_of_exponent_le hBase hA'
  simpa only [Real.rpow_natCast] using hPow

end PeriodicBands
