module

public import NHBandPoisson.OpenPointwiseEigenlineKernel
public import NHBandPoisson.LeftEigenlineKernel
public import NHBandPoisson.BoxResolventTranspose

/-! Adjoint symmetry transports the open right-eigenline intensity to
the actual left eigenlines. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem openMatrixLaw_map_conjugate (W ℓ : ℕ) :
    (openMatrixLaw W ℓ).map (fun A : BandMatrix W ℓ ↦ Matrix.of (fun i j ↦ Complex.conjCLE (A i j))) =
      openMatrixLaw W ℓ := by
  let f (A : BandMatrix W ℓ) : BandMatrix W ℓ := Matrix.of (fun i j ↦ Complex.conjCLE (A i j))
  let g (x : OpenDirectedEntry W ℓ → ℂ) : OpenDirectedEntry W ℓ → ℂ := fun p ↦ Complex.conjCLE (x p)
  have hf : Measurable f := Measurable.of_eval fun i ↦
    Measurable.of_eval fun j ↦ Complex.conjCLE.continuous.measurable.comp Matrix.measurable_apply
  have hg : Measurable g := Measurable.of_eval fun p ↦
    Complex.conjCLE.continuous.measurable.comp (measurable_pi_apply p)
  have hG : (openSampleLaw W ℓ).map g = openSampleLaw W ℓ := by
    unfold openSampleLaw
    rw [Measure.pi_map_pi (f := fun _ ↦ ⇑Complex.conjCLE)
      (fun _ ↦ Complex.conjCLE.continuous.measurable.aemeasurable)]
    simp only [entryLaw_map_conj]
  have he : f ∘ assembleOpen = assembleOpen ∘ g := by
    funext x i j
    by_cases h : OpenAdjacent i.1 j.1 <;> simp [f,g,assembleOpen,h]
  change (openMatrixLaw W ℓ).map f = _
  rw [openMatrixLaw,Measure.map_map hf (continuous_assembleOpen W ℓ).measurable,he,
    ← Measure.map_map (continuous_assembleOpen W ℓ).measurable hg,hG]

theorem openMatrixLaw_map_adjoint (W ℓ : ℕ) :
    (openMatrixLaw W ℓ).map Matrix.conjTranspose=openMatrixLaw W ℓ := by
  let f (A : BandMatrix W ℓ) : BandMatrix W ℓ := Matrix.of (fun i j ↦ Complex.conjCLE (A i j))
  have hf : Measurable f := Measurable.of_eval fun i ↦
    Measurable.of_eval fun j ↦ Complex.conjCLE.continuous.measurable.comp Matrix.measurable_apply
  change (openMatrixLaw W ℓ).map (f ∘ Matrix.transpose)=_
  have hT : Measurable (Matrix.transpose : BandMatrix W ℓ → BandMatrix W ℓ) :=
    continuous_id.matrix_transpose.measurable
  rw [← Measure.map_map hf hT,openMatrixLaw_map_transpose]
  exact openMatrixLaw_map_conjugate W ℓ

noncomputable def openLeftEigenpairCountingMeasure (W ℓ : ℕ) : Measure (EigenpairMark W ℓ) :=
  ∑ j : Fin (Fintype.card (Site W ℓ)), (openMatrixLaw W ℓ).map (indexedLeftEigenpair j)

theorem openLeftEigenpairCountingMeasure_eq_map (W ℓ : ℕ) :
    openLeftEigenpairCountingMeasure W ℓ =
      (openRightEigenpairCountingMeasure W ℓ).map conjugateSpectralMark := by
  ext S hS
  rw [Measure.map_apply measurable_conjugateSpectralMark hS,openLeftEigenpairCountingMeasure,
    openRightEigenpairCountingMeasure,Measure.finsetSum_apply,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let f : BandMatrix W ℓ → EigenpairMark W ℓ := conjugateSpectralMark ∘ indexedRightEigenpair j
  have hf : Measurable f := measurable_conjugateSpectralMark.comp (measurable_indexedRightEigenpair j)
  have h : (openMatrixLaw W ℓ).map (indexedLeftEigenpair j) = (openMatrixLaw W ℓ).map f := by
    change (openMatrixLaw W ℓ).map (f ∘ Matrix.conjTranspose) = (openMatrixLaw W ℓ).map f
    rw [← Measure.map_map hf (continuous_adjoint W ℓ).measurable,openMatrixLaw_map_adjoint]
  rw [h,Measure.map_apply hf hS,Measure.map_apply (measurable_indexedRightEigenpair j)
    (measurable_conjugateSpectralMark hS)]
  rfl

noncomputable def openLeftPointwiseEigenlineKernel (m n : ℕ) : Kernel ℂ (BandMatrix (m+1) (n+1)) :=
  (openRightPointwiseEigenlineKernel m n).comap Complex.conjCLE Complex.conjCLE.continuous.measurable

theorem isMarkovKernel_openLeftPointwiseEigenlineKernel (m n : ℕ) :
    IsMarkovKernel (openLeftPointwiseEigenlineKernel m n) := by
  let : IsMarkovKernel (openRightPointwiseEigenlineKernel m n) := isMarkovKernel_openRightPointwiseEigenlineKernel m n
  exact Kernel.IsMarkovKernel.comap _ Complex.conjCLE.continuous.measurable

theorem lintegral_openCountingMeasure_leftPointwiseEigenlineKernel (m n : ℕ)
    {F : EigenpairMark (m+1) (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂openLeftEigenpairCountingMeasure (m+1) (n+1)) =
      ∫⁻ z : ℂ, (((m+1)*(n+1):ℕ):ℝ≥0∞)*finiteOpenDensity (m+1) (n+1) z *
        ∫⁻ P,F (Complex.conjCLE z,P) ∂openLeftPointwiseEigenlineKernel m n (Complex.conjCLE z) := by
  have hF' : Measurable (fun p : EigenpairMark (m+1) (n+1) ↦ F (conjugateSpectralMark p)) :=
    hF.comp measurable_conjugateSpectralMark
  rw [openLeftEigenpairCountingMeasure_eq_map,lintegral_map hF measurable_conjugateSpectralMark,
    lintegral_openCountingMeasure_rightPointwiseEigenlineKernel m n hF']
  apply lintegral_congr
  intro z
  simp only [openLeftPointwiseEigenlineKernel,Kernel.comap_apply,conjugateSpectralMark,
    Complex.conjCLE_apply,starRingEnd_apply,star_star]

end NHBandPoisson
