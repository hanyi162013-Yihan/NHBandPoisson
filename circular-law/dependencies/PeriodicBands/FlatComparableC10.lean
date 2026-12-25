module

public import PeriodicBands.AmbientComparableC10
public import PeriodicBands.VariableFlatMatrixLaw

/-! # C.10 on the flat original independent-entry array

The matrix index has cardinality M and carries the given coarse block
partition. The probability is the actual nested row/column product of
the prescribed original entry laws. The H0 factor is intrinsic to this
flat matrix and includes only off-diagonal coarse blocks.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem finite_family_original_flat_C10
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (R : ℕ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, ∀ hDim : variableBlockDimension v r = M, (∀ k < r, M ≤ R * v k) →
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ,
      (∀ k < r, ∀ i j, θ k i j ∈ Set.Icc ell L) →
      ∀ outsideLaws : Fin M → Fin M → RealEntryLaw, ∀ η : Fin M → Fin M → ℝ,
      VariableDiagonalWeightsZero v η r (variableBlockIndexEquivFin v r M hDim).toEmbedding →
      ∀ B C : ℝ, (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M → 0 ≤ C →
      ∀ D : Matrix (Fin M) (Fin M) ℂ, ‖D‖ ≤ C →
      (flatOriginalVariableLaw laws outsideLaws v tags r (variableBlockIndexEquivFin v r M hDim).toEmbedding).real
        {x | flatOriginalVariableMatrix M v θ η D r (variableBlockIndexEquivFin v r M hDim).toEmbedding x ∈
          VariableMatrixSpectralFailure v r M (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r)} ≤
        min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  obtain ⟨c, hc, hBounds⟩ := finite_family_original_ambient_comparable_C10 laws hell hL R hR
  refine ⟨c, hc, ?_⟩
  intro r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with M hTail hM
  intro v hDim hAspect tags θ hθ outsideLaws η hZero B C hVariance hC D hD
  let e := (variableBlockIndexEquivFin v r M hDim).toEmbedding
  let E := VariableMatrixSpectralFailure v r M (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r)
  let μ := Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))
  have hMPos : 0 < M := by omega
  have hPos : ∀ k < r, 0 < v k := by
    intro k hk
    by_contra h
    have hv : v k = 0 := by omega
    have hAsp := hAspect k hk
    rw [hv, Nat.mul_zero] at hAsp
    omega
  have hBound : (originalVariableBlockLaw μ laws v tags r).real
      {z | ambientNormalizedVariableMatrix M v θ r (originalVariableOutside v r M hDim η D) z ∈ E} ≤
      min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
        3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
    have h := hTail v hDim hAspect tags θ hθ outsideLaws η B C hVariance hC D hD
    simpa only [E, VariableMatrixSpectralFailure, Set.mem_ofPred_eq, variableMatrixScale_ambient] using h
  have hEq := original_variable_matrix_event_probability_eq_flat laws outsideLaws M hMPos v tags θ η D r e
    hZero hPos E (variableMatrixSpectralFailure_measurableSet v r M _ _ _)
  rw [originalVariableOutside_eq_raw M v r hDim η D] at hBound
  change (Measure.pi (fun i => Measure.pi (fun j => (variableFlatEntryLaw laws outsideLaws v tags r e i j).law))).real
    {x | flatOriginalVariableMatrix M v θ η D r e x ∈ E} ≤ _
  rw [← hEq]
  exact hBound

theorem original_flat_C10_scale_second_moment {F : Type*} (laws : F → RealEntryLaw)
    (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ) (r : ℕ) (hDim : variableBlockDimension v r = M)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ)
    (outsideLaws : Fin M → Fin M → RealEntryLaw) (η : Fin M → Fin M → ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ)
    (hZero : VariableDiagonalWeightsZero v η r (variableBlockIndexEquivFin v r M hDim).toEmbedding)
    (hPos : ∀ k < r, 0 < v k) {B C : ℝ}
    (hVariance : (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, variableMatrixScale v r M
      (flatOriginalVariableMatrix M v θ η D r (variableBlockIndexEquivFin v r M hDim).toEmbedding x) ^ 2
      ∂flatOriginalVariableLaw laws outsideLaws v tags r (variableBlockIndexEquivFin v r M hDim).toEmbedding) ≤
        2 + 4 * (B + C ^ 2) := by
  let e := (variableBlockIndexEquivFin v r M hDim).toEmbedding
  let μ := Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))
  let ν := originalVariableBlockLaw μ laws v tags r
  let g := fun x => variableMatrixScale v r M (flatOriginalVariableMatrix M v θ η D r e x) ^ 2
  have hMeas : Measurable g :=
    ((variableMatrixScale_measurable v r M).comp (flatOriginalVariableMatrix_measurable M v θ η D r e)).pow_const 2
  have hMP := variableFlatLabels_measurePreserving laws outsideLaws v tags r e
  have hEq := EllipticLaw.integral_comp_measurePreserving hMP (g := g) hMeas.aestronglyMeasurable
  have hPoint (z : VariableBlockSamples (Fin M → Fin M → ℝ) v r) :
      g (variableFlatLabels v r e z) =
        variableOutsideScale v r M (variableRawOutsideData M v r e η D) (variableOutside v r z) ^ 2 := by
    dsimp only [g, flatOriginalVariableMatrix]
    rw [← ambient_variable_matrix_flat_identity M hM v θ η D r e hZero hPos z]
    rw [variableMatrixScale_ambient]
  have hIntegral : (∫ z, g (variableFlatLabels v r e z) ∂ν) =
      ∫ z, variableOutsideScale v r M (variableRawOutsideData M v r e η D) (variableOutside v r z) ^ 2 ∂ν :=
    integral_congr_ae (ae_of_all ν hPoint)
  have hNative := original_variable_scale_second_moment_full_law laws v r M hM hDim tags outsideLaws η D hVariance hC hD
  rw [originalVariableOutside_eq_raw M v r hDim η D] at hNative
  exact (hEq.symm.trans hIntegral).trans_le hNative

end PeriodicBands
