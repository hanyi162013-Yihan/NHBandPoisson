module

public import PeriodicBands.FlatComparableC10
public import PeriodicBands.ComplexComparableSingularBounds
public import PeriodicBands.ComplexAmbientVariableMatrix

/-! # C.10 for arbitrary outside sampling with a proved mean-energy budget

This form allows arbitrary physical block embeddings. It does not tie the
outside coordinates to the canonical finite equivalence used in older wrappers.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem finite_family_complex_ambient_C10_energy
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (R : ℕ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, variableBlockDimension v r = M → (∀ k < r, M ≤ R * v k) →
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ,
      (∀ k < r, ∀ i j, ‖θ k i j‖ ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ off : Ω → VariableBlockOutsideData v r, Measurable off →
      Integrable (fun x => variableOutsideEnergy v r (off x)) μ →
      ∀ B : ℝ, (∫ x, variableOutsideEnergy v r (off x) ∂μ) ≤ B * M →
      (complexVariableBlockLaw μ laws v tags r).real
        {x | complexAmbientVariableMatrix M v θ r off x ∈ VariableMatrixSpectralFailure v r M
          (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r)} ≤
        min 1 ((r : ℝ) * B / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hell' : 0 < ell / Real.sqrt (R : ℝ) := div_pos hell (Real.sqrt_pos.mpr hRR)
  obtain ⟨c, hc, hBounds⟩ := finite_family_complex_comparable_singular_bounds laws hell' hL
  refine ⟨c, hc, ?_⟩
  intro r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds R hR r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with M hTail hM
  intro v hDim hAspect tags θ hθ Ω _mΩ μ hμ off hOff hEnergy B hMean
  letI : IsProbabilityMeasure μ := hμ
  have hMPos : 0 < M := by omega
  have hWeights : ∀ k < r, ∀ i j, ‖complexAmbientSquareWeights M (v k) (θ k) i j‖ ∈
      Set.Icc (ell / Real.sqrt (R : ℝ)) L := by
    intro k hk
    have hwPos : 0 < v k := by
      by_contra h
      have hv : v k = 0 := by omega
      have hAsp := hAspect k hk
      rw [hv, Nat.mul_zero] at hAsp
      omega
    have hwM : v k ≤ M := (variableBlockWidth_le_dimension v r k hk).trans_eq hDim
    exact complex_ambient_square_weight_bounds hR hwPos hMPos hwM (hAspect k hk) hell hL (θ k) (hθ k hk)
  have hRaw := hTail v hDim hAspect tags (fun k => complexAmbientSquareWeights M (v k) (θ k)) hWeights
    Ω μ hμ off hOff
  have hCap := variable_outside_norm_cap_probability μ hMPos off hEnergy hMean
  have hCapTerm : (r : ℝ) * μ.real {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} ≤
      (r : ℝ) * B / (M : ℝ) ^ 3 := by
    apply (mul_le_mul_of_nonneg_left hCap (Nat.cast_nonneg r : (0 : ℝ) ≤ r)).trans_eq
    ring
  have hBound : (complexVariableBlockLaw μ laws v tags r).real
      {x | complexAmbientVariableMatrix M v θ r off x ∈ VariableMatrixSpectralFailure v r M
        (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r)} ≤
      min 1 ((r : ℝ) * μ.real {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} +
        C₀ * coarseLeastSingularRate M + 3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
    simpa only [VariableMatrixSpectralFailure, Set.mem_ofPred_eq, complex_variable_matrix_scale_ambient] using! hRaw
  exact hBound.trans (min_le_min le_rfl (add_le_add (add_le_add hCapTerm le_rfl) le_rfl))

end PeriodicBands
