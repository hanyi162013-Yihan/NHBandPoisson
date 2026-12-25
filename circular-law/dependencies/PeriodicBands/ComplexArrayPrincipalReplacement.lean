module

public import PeriodicBands.ComplexPrincipalReplacement
public import PeriodicBands.ComplexPrincipalReplacementSampling

/-! # Entropy-free replacement for actual full independent-entry array marginals

The hypotheses state the literal original array product marginals and their
shared exterior labels. Product exposure and all Frobenius bounds are derived.
No tail, inverse-moment, conditional-center, or area comparison is assumed.
The entry laws and amplitudes are genuinely complex.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4 Filter
open scoped BigOperators ENNReal Matrix.Norms.Elementwise Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

theorem finite_family_complex_array_principal_replacement
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → w ≤ m →
      ∀ (tagsX tagsY : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → F),
      (∀ i j, tagsX (Sum.inl i) j = tagsY (Sum.inl i) j) →
      (∀ i j, tagsX (Sum.inr i) (Sum.inl j) = tagsY (Sum.inr i) (Sum.inl j)) →
      ∀ a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ,
      (∀ i j, ‖complexPrincipalReplacementWeights a i j‖ ∈ Set.Icc ell U) →
      ∀ (Λ : Type*) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ],
      ∀ (tX tY : Λ → (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ),
      MeasurePreserving tX μ (Measure.pi (fun i => Measure.pi (fun j => (laws (tagsX i j)).law))) →
      MeasurePreserving tY μ (Measure.pi (fun i => Measure.pi (fun j => (laws (tagsY i j)).law))) →
      (∀ q, (splitPivotSquare (tX q)).1 = (splitPivotSquare (tY q)).1) →
      ∀ (s : Set ℂ), volume s ≠ ∞ → IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s →
      ∀ V : ℝ, (∑ i, ∑ j, ‖a i j‖ ^ 2) ≤ V * (w + m : ℕ) →
      (∫ q : Λ × ℂ, |normalizedLogDet (complexAmplitudeMatrix a (tX q.1)) q.2 -
        normalizedLogDet (complexAmplitudeMatrix a (tY q.1)) q.2| ∂μ.prod (volume.restrict s)) ≤
        principalReplacementEnvelope c s V w (w + m) := by
  obtain ⟨c, hc, hComp⟩ := finite_family_complex_principal_replacement laws hell hU
  refine ⟨c, hc, ?_⟩
  filter_upwards [hComp, eventually_ge_atTop 1] with w hComp hw1
  intro m hm hWM tagsX tagsY hTop hLeft a hθ Λ mΛ μ hμ tX tY hX hY hShared s hs hz2 V hBudget
  let lawsX := fun i j => laws (tagsX i j)
  let lawsY := fun i j => laws (tagsY i j)
  let ρ := complexPrincipalReplacementOutsideLaw lawsX
  let o := fun q => (splitPivotSquare (tX q)).1
  let x := fun q => (splitPivotSquare (tX q)).2
  let y := fun q => (splitPivotSquare (tY q)).2
  let B := complexPrincipalReplacementB a
  let C := complexPrincipalReplacementC a
  let E := complexPrincipalReplacementE a
  let θ := complexPrincipalReplacementWeights a
  let swap := Equiv.sumComm (Fin w) (Fin m)
  have hReadouts := complex_principal_replacement_coupled_readouts μ lawsX lawsY
    (fun i j => congrArg laws (hTop i j)) (fun i j => congrArg laws (hLeft i j)) tX tY hX hY hShared
  have hBCE := complex_principal_replacement_blocks_measurable a
  have hMatrixX (q : Λ) : Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q)) =
      (complexAmplitudeMatrix a (tX q)).submatrix swap swap :=
    complex_principal_replacement_array_decomposition (by omega) a (tX q)
  have hMatrixY (q : Λ) : Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q)) =
      (complexAmplitudeMatrix a (tY q)).submatrix swap swap := by
    change Matrix.fromBlocks (complexRectangularNoise θ (splitPivotSquare (tY q)).2)
      (B (splitPivotSquare (tX q)).1) (C (splitPivotSquare (tX q)).1) (E (splitPivotSquare (tX q)).1) = _
    rw [hShared q]
    exact complex_principal_replacement_array_decomposition (by omega) a (tY q)
  have hEnergyX := complex_amplitude_energy_readout μ lawsX a tX hX
  have hEnergyY := complex_amplitude_energy_readout μ lawsY a tY hY
  have hFX : Integrable (fun q => matrixFrobeniusSq (Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q)))) μ := by
    simpa only [hMatrixX, matrix_frobenius_sq_reindex] using hEnergyX.1
  have hFY : Integrable (fun q => matrixFrobeniusSq (Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q)))) μ := by
    simpa only [hMatrixY, matrix_frobenius_sq_reindex] using hEnergyY.1
  have hMeanX : (∫ q, matrixFrobeniusSq (Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q))) ∂μ) ≤ V * (w + m : ℕ) := by
    simpa only [hMatrixX, matrix_frobenius_sq_reindex, hEnergyX.2] using hBudget
  have hMeanY : (∫ q, matrixFrobeniusSq (Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q))) ∂μ) ≤ V * (w + m : ℕ) := by
    simpa only [hMatrixY, matrix_frobenius_sq_reindex, hEnergyY.2] using hBudget
  have hResult := hComp m hm hWM (fun i j => tagsX (Sum.inr i) (Sum.inr j))
    (fun i j => tagsY (Sum.inr i) (Sum.inr j)) θ hθ (PivotSquareOutside ℂ m w) Λ ρ μ
    B C E hBCE.1 hBCE.2.1 hBCE.2.2 o x y hReadouts.1 hReadouts.2 s hs hz2 V hFX hFY hMeanX hMeanY
  simpa only [hMatrixX, hMatrixY, normalized_log_det_equiv] using hResult

end PeriodicBands
