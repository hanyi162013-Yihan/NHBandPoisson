module

public import NHBandPoisson.PinnedLineKernel

/-! Conjugating the spectral coordinate converts the adjoint right-eigenline law
to the left-eigenline law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Keep the line and conjugate the spectral mark. -/
noncomputable def conjugateSpectralMark (p : EigenpairMark W ℓ) : EigenpairMark W ℓ :=
  (Complex.conjCLE p.1, p.2)

theorem measurable_conjugateSpectralMark : Measurable (conjugateSpectralMark (W := W) (ℓ := ℓ)) :=
  (Complex.conjCLE.continuous.measurable.comp measurable_fst).prodMk measurable_snd

/-- Mark the left line using the eigenvalue ordering of the adjoint. -/
noncomputable def indexedLeftEigenpair (j : Fin (Fintype.card (Site W ℓ))) (A : BandMatrix W ℓ) :
    EigenpairMark W ℓ :=
  conjugateSpectralMark (indexedRightEigenpair j Aᴴ)

theorem measurable_indexedLeftEigenpair (j : Fin (Fintype.card (Site W ℓ))) :
    Measurable (indexedLeftEigenpair j) :=
  measurable_conjugateSpectralMark.comp ((measurable_indexedRightEigenpair j).comp (continuous_adjoint W ℓ).measurable)

theorem indexedLeftEigenpair_spec {A : BandMatrix W ℓ} (hA : Aᴴ.charpoly.Separable)
    (j : Fin (Fintype.card (Site W ℓ))) :
    ∃ v, totalMass v = 1 ∧ LeftEigenpair A (indexedLeftEigenpair j A).1 v ∧
      (indexedLeftEigenpair j A).2 = lineProjector v := by
  obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hA j
  refine ⟨v, hv, ?_, hP⟩
  change RightEigenpair Aᴴ (Complex.conjCLE (Complex.conjCLE (orderedEigenvalues Aᴴ j))) v
  simpa only [Complex.conjCLE_apply, starRingEnd_apply, star_star] using he

/-- Expected counting measure of the actual left eigenpairs. -/
noncomputable def leftEigenpairCountingMeasure (W ℓ : ℕ) : Measure (EigenpairMark W ℓ) :=
  ∑ j : Fin (Fintype.card (Site W ℓ)), (matrixLaw W ℓ).map (indexedLeftEigenpair j)

theorem leftEigenpairCountingMeasure_eq_map (W ℓ : ℕ) :
    leftEigenpairCountingMeasure W ℓ =
      (rightEigenpairCountingMeasure W ℓ).map conjugateSpectralMark := by
  ext S hS
  rw [Measure.map_apply measurable_conjugateSpectralMark hS,
    leftEigenpairCountingMeasure, rightEigenpairCountingMeasure, Measure.finsetSum_apply, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let f : BandMatrix W ℓ → EigenpairMark W ℓ := conjugateSpectralMark ∘ indexedRightEigenpair j
  have hf : Measurable f := measurable_conjugateSpectralMark.comp (measurable_indexedRightEigenpair j)
  have h : (matrixLaw W ℓ).map (indexedLeftEigenpair j) = (matrixLaw W ℓ).map f := by
    change (matrixLaw W ℓ).map (f ∘ Matrix.conjTranspose) = (matrixLaw W ℓ).map f
    rw [← Measure.map_map hf (continuous_adjoint W ℓ).measurable, matrixLaw_map_adjoint]
  rw [h, Measure.map_apply hf hS, Measure.map_apply (measurable_indexedRightEigenpair j)
    (measurable_conjugateSpectralMark hS)]
  rfl

/-- The left eigenline law at a prescribed spectral parameter. -/
noncomputable def leftPointwiseEigenlineKernel (m n : ℕ) : Kernel ℂ (BandMatrix (m + 1) (n + 1)) :=
  (rightPointwiseEigenlineKernel m n).comap Complex.conjCLE Complex.conjCLE.continuous.measurable

theorem isMarkovKernel_leftPointwiseEigenlineKernel (m n : ℕ) (hn : 4 ≤ n + 1) :
    IsMarkovKernel (leftPointwiseEigenlineKernel m n) := by
  let : IsMarkovKernel (rightPointwiseEigenlineKernel m n) := isMarkovKernel_rightPointwiseEigenlineKernel m n hn
  exact Kernel.IsMarkovKernel.comap _ Complex.conjCLE.continuous.measurable

/-- Left disintegration, with its spectral marginal parametrized by conjugating
the variable of integration. -/
theorem lintegral_countingMeasure_leftPointwiseEigenlineKernel (m n : ℕ) (hn : 4 ≤ n + 1)
    {F : EigenpairMark (m + 1) (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂leftEigenpairCountingMeasure (m + 1) (n + 1)) =
      ∫⁻ z : ℂ, (pinnedChartMassConstantWidth m n * pinnedProfilePartition m n z) *
        ∫⁻ P, F (Complex.conjCLE z,P) ∂leftPointwiseEigenlineKernel m n (Complex.conjCLE z) := by
  have hF' : Measurable (fun p : EigenpairMark (m + 1) (n + 1) ↦ F (conjugateSpectralMark p)) :=
    hF.comp measurable_conjugateSpectralMark
  rw [leftEigenpairCountingMeasure_eq_map, lintegral_map hF measurable_conjugateSpectralMark,
    lintegral_countingMeasure_rightPointwiseEigenlineKernel m n hn hF']
  apply lintegral_congr
  intro z
  simp only [leftPointwiseEigenlineKernel, Kernel.comap_apply, conjugateSpectralMark,
    Complex.conjCLE_apply, starRingEnd_apply, star_star]

end NHBandPoisson
