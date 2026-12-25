module

public import PeriodicBands.FlatComparableC10
public import PeriodicBands.FiniteOriginalMatrixLaw

/-! # C.10 for the original independent array on Fin M

Both singular conclusions and the intrinsic off-block second moment are
statements about the actual flat independent array of original entry laws.
The finite block partition is carried by the canonical equivalence with Fin M.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem finite_family_original_array_C10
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
      (finiteOriginalArrayLaw laws outsideLaws v tags r (variableBlockIndexEquivFin v r M hDim)).real
        {x | finiteOriginalMatrix v θ η D r (variableBlockIndexEquivFin v r M hDim) x ∈
          FiniteMatrixSpectralFailure v r (variableInverseExponent r) (5 ^ r)
            (coarsePowerQuantileConstant c r) (variableBlockIndexEquivFin v r M hDim)} ≤
        min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  obtain ⟨c, hc, hBounds⟩ := finite_family_original_flat_C10 laws hell hL R hR
  refine ⟨c, hc, ?_⟩
  intro r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail] with M hTail
  intro v hDim hAspect tags θ hθ outsideLaws η hZero B C hVariance hC D hD
  have hBound := hTail v hDim hAspect tags θ hθ outsideLaws η hZero B C hVariance hC D hD
  let e := variableBlockIndexEquivFin v r M hDim
  let E := VariableMatrixSpectralFailure v r M (variableInverseExponent r) (5 ^ r)
    (coarsePowerQuantileConstant c r)
  have hEq := finite_original_matrix_event_probability_eq laws outsideLaws v tags θ η D r e E
    (variableMatrixSpectralFailure_measurableSet v r M _ _ _)
  change (finiteOriginalArrayLaw laws outsideLaws v tags r e).real
    {x | (finiteOriginalMatrix v θ η D r e x).submatrix e e ∈ E} ≤ _
  rw [hEq]
  exact hBound

theorem original_array_C10_scale_second_moment {F : Type*} (laws : F → RealEntryLaw)
    (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ) (r : ℕ) (hDim : variableBlockDimension v r = M)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ)
    (outsideLaws : Fin M → Fin M → RealEntryLaw) (η : Fin M → Fin M → ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ)
    (hZero : VariableDiagonalWeightsZero v η r (variableBlockIndexEquivFin v r M hDim).toEmbedding)
    (hPos : ∀ k < r, 0 < v k) {B C : ℝ}
    (hVariance : (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, finiteMatrixScale v r (variableBlockIndexEquivFin v r M hDim)
      (finiteOriginalMatrix v θ η D r (variableBlockIndexEquivFin v r M hDim) x) ^ 2
      ∂finiteOriginalArrayLaw laws outsideLaws v tags r (variableBlockIndexEquivFin v r M hDim)) ≤
        2 + 4 * (B + C ^ 2) := by
  let e := variableBlockIndexEquivFin v r M hDim
  let g := fun x => variableMatrixScale v r M (flatOriginalVariableMatrix M v θ η D r e.toEmbedding x) ^ 2
  have hMeas : Measurable g :=
    ((variableMatrixScale_measurable v r M).comp (flatOriginalVariableMatrix_measurable M v θ η D r e.toEmbedding)).pow_const 2
  have hMP := finiteOriginalLabels_measurePreserving laws outsideLaws v tags r e
  have hEq := EllipticLaw.integral_comp_measurePreserving hMP (g := g) hMeas.aestronglyMeasurable
  have hPoint (x : Fin M → Fin M → ℝ) :
      finiteMatrixScale v r e (finiteOriginalMatrix v θ η D r e x) ^ 2 =
      g (fun i j => x (e i) (e j)) := by
    dsimp only [finiteMatrixScale, g]
    rw [finiteOriginalMatrix_pullback]
  have hIntegral := integral_congr_ae (ae_of_all (finiteOriginalArrayLaw laws outsideLaws v tags r e) hPoint)
  have hBound := original_flat_C10_scale_second_moment laws M hM v r hDim tags θ outsideLaws η D hZero hPos hVariance hC hD
  exact (hIntegral.trans hEq).trans_le hBound

end PeriodicBands
