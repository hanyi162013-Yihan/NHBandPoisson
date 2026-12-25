module

public import PeriodicBands.ComplexVariableJointQuantiles
public import PeriodicBands.VariableOutsideScale
public import PeriodicBands.CoarseLeastSingularBound
public import PeriodicBands.InverseQuantilePowerBounds

/-! # Original lower singular quantiles for comparable unequal blocks -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem finite_family_complex_variable_lower_quantiles
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ r : ℕ,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, variableBlockDimension v r = M → (∀ k < r, M ≤ R * v k) →
      ∀ q₀ : ℕ, 2 ≤ q₀ →
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ,
      (∀ k < r, ∀ i j, ‖θ k i j‖ ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ off : Ω → VariableBlockOutsideData v r, Measurable off →
      (complexVariableBlockLaw μ laws v tags r).real
        {z | matrixSingularValues (complexVariableMatrix v θ r off z) (M - 1) <
            1 / (M : ℝ) ^ variableInverseExponent r ∨
          ∃ j : Fin M, coarseQuantileIndex q₀ r ≤ j.val ∧
            matrixSingularValues (complexVariableMatrix v θ r off z) (M - j.val - 1) <
              (1 / (coarsePowerQuantileConstant c r *
                variableOutsideScale v r M off (complexVariableOutside v r z) ^ (5 ^ r))) *
                  ((j.val : ℝ) / M) ^ (5 ^ r)} ≤
        min 1 ((r : ℝ) * μ.real {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} +
          C₀ * coarseLeastSingularRate M + 3 * r * (M : ℝ) ^ 2 * Real.exp (-c * q₀)) := by
  obtain ⟨c, hc, hJoint⟩ := finite_family_complex_variable_joint_quantiles laws hell hL
  refine ⟨c, hc, ?_⟩
  intro R hR r
  obtain ⟨C₀, hC₀, hTail⟩ := hJoint R hR r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with M hTail hM
  intro v hDim hAspect q₀ hq₀ tags θ hθ Ω _mΩ μ hμ off hOff
  letI : IsProbabilityMeasure μ := hμ
  let H := variableOutsideScale v r M off
  let T := complexVariableMatrix v θ r off
  let ν := complexVariableBlockLaw μ laws v tags r
  have hMPos : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMPos
  have hH (ω : Ω) : 1 ≤ H ω := variableOutsideScale_ge_one v r M off ω
  have hEnergy (ω : Ω) : variableCrossEnergy v r (off ω) ≤ H ω ^ 2 * M :=
    energy_le_coarseHilbertSchmidtScale hMPos (variableCrossEnergy_nonneg v r _)
  have hRaw := hTail v hDim.le (fun k hk =>
    ⟨(variableBlockWidth_le_dimension v r k hk).trans_eq hDim, hAspect k hk⟩) q₀ hq₀ tags θ hθ Ω μ hμ
    off hOff H (variableOutsideScale_measurable v r M off hOff) hH hEnergy
  have hCard : Fintype.card (VariableBlockIndex v r) = M := (variableBlockIndex_card v r).trans hDim
  have hDimPos : 0 < Fintype.card (VariableBlockIndex v r) := by rw [hCard]; exact hMPos
  have hSub : {z | matrixSingularValues (T z) (M - 1) < 1 / (M : ℝ) ^ variableInverseExponent r ∨
      ∃ j : Fin M, coarseQuantileIndex q₀ r ≤ j.val ∧ matrixSingularValues (T z) (M - j.val - 1) <
        (1 / (coarsePowerQuantileConstant c r * H (complexVariableOutside v r z) ^ (5 ^ r))) *
          ((j.val : ℝ) / M) ^ (5 ^ r)} ⊆
      {z | ¬IsUnit (T z) ∨ (M : ℝ) ^ variableInverseExponent r < ‖(T z)⁻¹‖ ∨
        ¬MatrixQuantileBound M (coarseQuantileIndex q₀ r) (coarsePowerQuantileConstant c r)
          (H (complexVariableOutside v r z)) (5 ^ r) (T z)⁻¹} := by
    intro z hz
    by_contra hNot
    have hGood : IsUnit (T z) ∧ ‖(T z)⁻¹‖ ≤ (M : ℝ) ^ variableInverseExponent r ∧
        MatrixQuantileBound M (coarseQuantileIndex q₀ r) (coarsePowerQuantileConstant c r)
          (H (complexVariableOutside v r z)) (5 ^ r) (T z)⁻¹ := by
      simpa only [Set.mem_ofPred_eq, not_or, not_not, not_lt] using hNot
    rcases hz with hz | ⟨j, hj, hz⟩
    · have hLower := matrix_least_singular_lower_of_inverse_norm hDimPos (T z) hGood.1
        (pow_pos hMR _) hGood.2.1
      rw [hCard] at hLower
      exact not_lt_of_ge hLower hz
    · have hjPos : 0 < j.val := by have hQ := coarseQuantileIndex_ge q₀ r; omega
      let j' : Fin (Fintype.card (VariableBlockIndex v r)) := ⟨j.val, by rw [hCard]; exact j.isLt⟩
      have hInv : MatrixQuantileBound (Fintype.card (VariableBlockIndex v r))
          (coarseQuantileIndex q₀ r) (coarsePowerQuantileConstant c r)
          (H (complexVariableOutside v r z)) (5 ^ r) (T z)⁻¹ := by simpa only [hCard] using hGood.2.2
      have hK : 0 < coarsePowerQuantileConstant c r := by linarith [(coarsePowerQuantileConstant_bounds c r).1]
      have hHPos : 0 < H (complexVariableOutside v r z) := by linarith [hH (complexVariableOutside v r z)]
      have hLower := matrix_original_quantile_lower_of_inverse_power (T z) hGood.1 hK hHPos hInv j' hj hjPos
      simp only [hCard, j'] at hLower
      exact not_lt_of_ge hLower hz
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans hRaw

end PeriodicBands
