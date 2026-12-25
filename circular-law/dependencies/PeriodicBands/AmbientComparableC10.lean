module

public import PeriodicBands.ComparableC10
public import PeriodicBands.AmbientBlockNormalization

/-! # C.10 with every original entry normalized by the total dimension M

The diagonal square coefficients are rescaled exactly. All constants are
uniform over the original comparable widths, law patterns, and means.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem finite_family_original_ambient_comparable_C10
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (R : ℕ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, ∀ hDim : variableBlockDimension v r = M, (∀ k < r, M ≤ R * v k) →
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ,
      (∀ k < r, ∀ i j, θ k i j ∈ Set.Icc ell L) →
      ∀ outsideLaws : Fin M → Fin M → RealEntryLaw, ∀ η : Fin M → Fin M → ℝ,
      ∀ B C : ℝ, (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M → 0 ≤ C →
      ∀ D : Matrix (Fin M) (Fin M) ℂ, ‖D‖ ≤ C →
      (originalVariableBlockLaw
        (Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))) laws v tags r).real
        {z | matrixSingularValues
            (ambientNormalizedVariableMatrix M v θ r (originalVariableOutside v r M hDim η D) z) (M - 1) <
            1 / (M : ℝ) ^ variableInverseExponent r ∨
          ∃ j : Fin M, (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val ∧
            matrixSingularValues
              (ambientNormalizedVariableMatrix M v θ r (originalVariableOutside v r M hDim η D) z) (M - j.val - 1) <
              (1 / (coarsePowerQuantileConstant c r *
                variableOutsideScale v r M (originalVariableOutside v r M hDim η D)
                  (variableOutside v r z) ^ (5 ^ r))) * ((j.val : ℝ) / M) ^ (5 ^ r)} ≤
        min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hell' : 0 < ell / Real.sqrt (R : ℝ) := div_pos hell (Real.sqrt_pos.mpr hRR)
  obtain ⟨c, hc, hBounds⟩ := finite_family_original_comparable_C10 laws hell' hL
  refine ⟨c, hc, ?_⟩
  intro r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds R hR r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with M hTail hM
  intro v hDim hAspect tags θ hθ outsideLaws η B C hVariance hC D hD
  have hMPos : 0 < M := by omega
  have hWeights : ∀ k < r, ∀ i j, ambientSquareWeights M (v k) (θ k) i j ∈
      Set.Icc (ell / Real.sqrt (R : ℝ)) L := by
    intro k hk
    have hwPos : 0 < v k := by
      by_contra h
      have hv : v k = 0 := by omega
      have hAsp := hAspect k hk
      rw [hv, Nat.mul_zero] at hAsp
      omega
    have hwM : v k ≤ M := (variableBlockWidth_le_dimension v r k hk).trans_eq hDim
    exact ambient_square_weight_bounds hR hwPos hMPos hwM (hAspect k hk) hell hL (θ k) (hθ k hk)
  exact hTail v hDim hAspect tags (fun k => ambientSquareWeights M (v k) (θ k)) hWeights
    outsideLaws η B C hVariance hC D hD

end PeriodicBands
