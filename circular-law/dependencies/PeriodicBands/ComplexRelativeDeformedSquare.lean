module

public import PeriodicBands.ComplexRelativeSquareProduct
public import PeriodicBands.RelativeSquareFailureRate

/-! # Revised Theorem 8.2 for genuinely complex finite-variance entry laws

The deformation is an arbitrary deterministic complex square. Neither a
norm restriction nor a near-zero logarithmic moment is assumed. The bad
event includes singular matrices explicitly, avoiding the total real-log
convention at zero. The real and imaginary parts of each entry may be dependent.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix BernoulliLinearAlgebra EllipticLaw.Section4
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem finite_family_complex_relative_deformed_square
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ tags : Fin N → Fin N → F, ∀ θ : Fin N → Fin N → ℂ,
      (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) → ∀ Q : Matrix (Fin N) (Fin N) ℂ,
      (Measure.pi (fun i : Fin N => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | ¬IsUnit (complexRectangularNoise θ x + Q) ∨
          Real.log ‖(complexRectangularNoise θ x + Q).det‖ <
            (1 - C * (1 + Real.log N) / N) * graphLogVolume Q - C * N} ≤
        min 1 (C / Real.sqrt N) := by
  obtain ⟨C₀, C₁, K, hC₀, hC₁, hK, hTail⟩ :=
    finite_family_complex_relative_square_product laws hell hL
  let C := C₀ + C₁ + L ^ 2 + K + 4
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCC₀ : C₀ ≤ C := by dsimp only [C]; nlinarith [sq_nonneg L]
  have hCC₁ : C₁ ≤ C := by dsimp only [C]; nlinarith [sq_nonneg L]
  have hCK : L ^ 2 + K + 3 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with N hTail hN
  intro tags θ hθ Q
  obtain ⟨a, _, rows, cols, hProduct⟩ := hTail tags θ hθ Q
  let r := a.1.val
  let s := N - a.1.val
  let θO := fun i j : Fin r ⊕ Fin s => θ (rows i) (cols j)
  let μ := complexPivotOutsideLaw (fun i j => laws (tags i j)) rows cols
  let ν := Measure.pi (fun i : Fin s => Measure.pi (fun j : Fin s =>
    (laws (tags (rows (Sum.inr i)) (cols (Sum.inr j)))).law))
  let ρ := Measure.pi (fun i : Fin N => Measure.pi (fun j => (laws (tags i j)).law))
  let readout := fun x : Fin N → Fin N → ℂ => splitPivotSquare (fun i j => x (rows i) (cols j))
  let A := fun z : PivotSquareOutside ℂ r s × (Fin s → Fin s → ℂ) =>
    Q.submatrix rows cols + orderedComplexPivotNoise N θO (assemblePivotSquare z.1 z.2)
  let threshold := (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q - C₀ * N
  let Bad := {z : PivotSquareOutside ℂ r s × (Fin s → Fin s → ℂ) |
    ¬IsUnit (A z) ∨ Real.log ‖(A z).det‖ < threshold}
  have hA : Measurable A := by
    have hNoise : Continuous (orderedComplexPivotNoise N θO) := by unfold orderedComplexPivotNoise; fun_prop
    exact measurable_const.add (hNoise.measurable.comp (assemble_pivot_square_measurable r s))
  have hDet : Measurable (fun z : PivotSquareOutside ℂ r s × (Fin s → Fin s → ℂ) => (A z).det) := by
    have h : Continuous (fun M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ => M.det) := by fun_prop
    exact h.measurable.comp hA
  have hBad : MeasurableSet Bad :=
    (hA matrix_isUnit_measurableSet).compl.union
      (measurableSet_lt (Real.measurable_log.comp hDet.norm) measurable_const)
  have hMP : MeasurePreserving readout ρ (μ.prod ν) :=
    ordered_pivot_square_measurePreserving (fun i j => (laws (tags i j)).law) rows cols
  have hEq : ρ.real (readout ⁻¹' Bad) = (μ.prod ν).real Bad :=
    congrArg ENNReal.toReal (hMP.measure_preimage hBad.nullMeasurableSet)
  have hMatrix (x : Fin N → Fin N → ℂ) :
      A (readout x) = (complexRectangularNoise θ x + Q).submatrix rows cols := by
    change Q.submatrix rows cols + orderedComplexPivotNoise N θO
      (assemblePivotSquare (splitPivotSquare (fun i j => x (rows i) (cols j))).1
        (splitPivotSquare (fun i j => x (rows i) (cols j))).2) = _
    rw [assemble_pivot_square_split]
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply, orderedComplexPivotNoise, complexRectangularNoise, θO]
    abel
  have hThreshold := relative_square_threshold_weaken (by omega : 0 < N)
    (graphLogVolume_nonneg Q) hCC₀ hCC₁
  have hSub : {x : Fin N → Fin N → ℂ | ¬IsUnit (complexRectangularNoise θ x + Q) ∨
      Real.log ‖(complexRectangularNoise θ x + Q).det‖ <
        (1 - C * (1 + Real.log N) / N) * graphLogVolume Q - C * N} ⊆ readout ⁻¹' Bad := by
    intro x hx
    have hNorm : ‖(A (readout x)).det‖ = ‖(complexRectangularNoise θ x + Q).det‖ := by
      rw [hMatrix x]
      exact norm_det_submatrix_equiv_equiv_complex rows cols _
    have hZero : (A (readout x)).det = 0 ↔ (complexRectangularNoise θ x + Q).det = 0 := by
      calc
        _ ↔ ‖(A (readout x)).det‖ = 0 := norm_eq_zero.symm
        _ ↔ ‖(complexRectangularNoise θ x + Q).det‖ = 0 := by rw [hNorm]
        _ ↔ _ := norm_eq_zero
    have hUnit : IsUnit (A (readout x)) ↔ IsUnit (complexRectangularNoise θ x + Q) := by
      simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using not_congr hZero
    change ¬IsUnit (A (readout x)) ∨ Real.log ‖(A (readout x)).det‖ < threshold
    rw [hUnit, hNorm]
    exact hx.imp id (fun h => lt_of_lt_of_le h hThreshold)
  apply le_min (measureReal_le_one (μ := ρ))
  apply (measureReal_mono (μ := ρ) (h₂ := measure_ne_top _ _) hSub).trans
  rw [hEq]
  have hProduct' : (μ.prod ν).real Bad ≤
      L ^ 2 / (N : ℝ) ^ 3 + Real.exp (-(N : ℝ)) + K / Real.sqrt N + Real.exp (-(N : ℝ) / 2) := hProduct
  apply hProduct'.trans
  apply (relative_square_failure_rate (by omega : 0 < N) (sq_nonneg L)).trans
  exact div_le_div_of_nonneg_right hCK (Real.sqrt_nonneg N)

end PeriodicBands
