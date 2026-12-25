module

public import PeriodicBands.ComplexVariableQuantileBounds
public import PeriodicBands.CoarseQuantileIndexGap

/-! # The complete C.10 index range for comparable unequal blocks -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem finite_family_complex_comparable_singular_bounds
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ r : ℕ,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, variableBlockDimension v r = M → (∀ k < r, M ≤ R * v k) →
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ,
      (∀ k < r, ∀ i j, ‖θ k i j‖ ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ off : Ω → VariableBlockOutsideData v r, Measurable off →
      (complexVariableBlockLaw μ laws v tags r).real
        {z | matrixSingularValues (complexVariableMatrix v θ r off z) (M - 1) <
            1 / (M : ℝ) ^ variableInverseExponent r ∨
          ∃ j : Fin M, (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val ∧
            matrixSingularValues (complexVariableMatrix v θ r off z) (M - j.val - 1) <
              (1 / (coarsePowerQuantileConstant c r *
                variableOutsideScale v r M off (complexVariableOutside v r z) ^ (5 ^ r))) *
                  ((j.val : ℝ) / M) ^ (5 ^ r)} ≤
        min 1 ((r : ℝ) * μ.real {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} +
          C₀ * coarseLeastSingularRate M +
            3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  obtain ⟨c, hc, hLower⟩ := finite_family_complex_variable_lower_quantiles laws hell hL
  refine ⟨c, hc, ?_⟩
  intro R hR r
  obtain ⟨C₀, hC₀, hTail⟩ := hLower R hR r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, coarse_quantile_fractional_index_gap r] with M hTail hGap
  intro v hDim hAspect tags θ hθ Ω _mΩ μ hμ off hOff
  letI : IsProbabilityMeasure μ := hμ
  let q₀ := ⌈(M : ℝ) ^ (1 / 8 : ℝ)⌉₊
  let ν := complexVariableBlockLaw μ laws v tags r
  have hSub : {z | matrixSingularValues (complexVariableMatrix v θ r off z) (M - 1) <
        1 / (M : ℝ) ^ variableInverseExponent r ∨
      ∃ j : Fin M, (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val ∧
        matrixSingularValues (complexVariableMatrix v θ r off z) (M - j.val - 1) <
          (1 / (coarsePowerQuantileConstant c r * variableOutsideScale v r M off (complexVariableOutside v r z) ^ (5 ^ r))) *
            ((j.val : ℝ) / M) ^ (5 ^ r)} ⊆
      {z | matrixSingularValues (complexVariableMatrix v θ r off z) (M - 1) <
        1 / (M : ℝ) ^ variableInverseExponent r ∨
      ∃ j : Fin M, coarseQuantileIndex q₀ r ≤ j.val ∧
        matrixSingularValues (complexVariableMatrix v θ r off z) (M - j.val - 1) <
          (1 / (coarsePowerQuantileConstant c r * variableOutsideScale v r M off (complexVariableOutside v r z) ^ (5 ^ r))) *
            ((j.val : ℝ) / M) ^ (5 ^ r)} := by
    intro z hz
    rcases hz with hz | ⟨j, hj, hz⟩
    · exact Or.inl hz
    · have hIndex : coarseQuantileIndex q₀ r ≤ j.val := by exact_mod_cast hGap.2.trans hj
      exact Or.inr ⟨j, hIndex, hz⟩
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply (hTail v hDim hAspect q₀ hGap.1 tags θ hθ Ω μ hμ off hOff).trans
  apply min_le_min le_rfl
  apply add_le_add le_rfl
  have hExp : Real.exp (-c * q₀) ≤ Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hCeil : (M : ℝ) ^ (1 / 8 : ℝ) ≤ (q₀ : ℝ) := Nat.le_ceil _
    nlinarith
  exact mul_le_mul_of_nonneg_left hExp (by positivity)

end PeriodicBands
