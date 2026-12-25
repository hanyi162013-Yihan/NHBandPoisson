module

public import NHBandPoisson.JointPhaseGaussianProfileLaw

/-! Independent complex Gaussian lines give a product law of the
two block-mass profiles and the within-block relative angles. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseSiteReferenceGaussian (W n : ℕ) : Measure (BandVector (W+2) (n+1)) :=
  Measure.pi (fun _ ↦ circularGaussian (1/2))

instance (W n : ℕ) : IsProbabilityMeasure (pathPhaseSiteReferenceGaussian W n) := by
  unfold pathPhaseSiteReferenceGaussian
  infer_instance

noncomputable def pathPhaseRawMassLaw (W n : ℕ) : Measure (Fin (n+1) → ℝ) :=
  Measure.pi (fun _ ↦ gammaMeasure (W+2) 1)

instance (W n : ℕ) : IsProbabilityMeasure (pathPhaseRawMassLaw W n) := by
  unfold pathPhaseRawMassLaw
  letI (_ : Fin (n+1)) : IsProbabilityMeasure (gammaMeasure (W+2) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  infer_instance

noncomputable def pathPhaseAnglePi (W n : ℕ) : Measure (Fin (n+1) → ℂ) :=
  Measure.pi (fun _ ↦ pathPhaseAngleLaw W)

instance (W n : ℕ) : IsProbabilityMeasure (pathPhaseAnglePi W n) := by
  unfold pathPhaseAnglePi
  infer_instance

theorem ae_pathPhaseAnglePi_norm_lt_one (W n : ℕ) :
    ∀ᵐ w ∂pathPhaseAnglePi W n, ∀ j,‖w j‖<1 := by
  rw [ae_all_iff]
  intro j
  have h := measurePreserving_eval (μ:=fun _ : Fin (n+1) ↦ pathPhaseAngleLaw W) j
  have h₁ : ∀ᵐ x ∂(pathPhaseAnglePi W n).map (Function.eval j),‖x‖<1 := by
    rw [show (pathPhaseAnglePi W n).map (Function.eval j)=pathPhaseAngleLaw W from h.map_eq]
    exact ae_pathPhaseAngleLaw_norm_lt_one W
  exact ae_of_ae_map h.measurable.aemeasurable h₁

theorem measurePreserving_pathPhaseSplitBlocks (W n : ℕ) :
    MeasurePreserving (fun v : BandVector (W+2) (n+1) ↦ fun (j : Fin (n+1)) (a : Fin (W+2)) ↦ v (j,a))
      (pathPhaseSiteReferenceGaussian W n)
      (Measure.pi (fun _ : Fin (n+1) ↦ Measure.pi (fun _ : Fin (W+2) ↦ circularGaussian (1/2)))) := by
  let F := Fin (n+1)
  let K := Fin (W+2)
  let e := Equiv.sigmaEquivProd F K
  let A := Σ _ : F, K
  let B := F × K
  let p := MeasurableEquiv.piCongrLeft (fun _ : A ↦ ℂ) e.symm
  let q := MeasurableEquiv.piCurry (fun (_ : F) (_ : K) ↦ ℂ)
  have hp := measurePreserving_piCongrLeft (fun _ : A ↦ circularGaussian (1/2)) e.symm
  have hq := measurePreserving_piCurry (fun (_ : F) (_ : K) ↦ circularGaussian (1/2))
  have h : (fun v : B → ℂ ↦ fun j a ↦ v (j,a))=q ∘ p := by
    funext v j a
    change v (j,a)=p v ⟨j,a⟩
    rw [piCongrLeft_complex_apply e]
    rfl
  rw [h]
  exact hq.comp hp

noncomputable def pathPhaseRawReferenceAngles (l r : BandVector (W+2) (n+1)) : Fin (n+1) → ℂ :=
  fun j ↦ gaussianBlockPairRelativeAngle W (fun a ↦ l (j,a)) (fun a ↦ r (j,a))

set_option maxHeartbeats 1800000 in
theorem measurePreserving_pathPhaseRawReference_masses_angles (W n : ℕ) :
    MeasurePreserving (fun p : BandVector (W+2) (n+1) × BandVector (W+2) (n+1) ↦
      ((blockMass p.1,blockMass p.2),pathPhaseRawReferenceAngles p.1 p.2))
      ((pathPhaseSiteReferenceGaussian W n).prod (pathPhaseSiteReferenceGaussian W n))
      (((pathPhaseRawMassLaw W n).prod (pathPhaseRawMassLaw W n)).prod (pathPhaseAnglePi W n)) := by
  let I := Fin (n+1)
  let K := Fin (W+2) → ℂ
  let ν := Measure.pi (fun _ : Fin (W+2) ↦ circularGaussian (1/2))
  let γ := gammaMeasure (W+2) 1
  let α := pathPhaseAngleLaw W
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by positivity : 0<(W+2:ℝ)) zero_lt_one
  have h₁ := (measurePreserving_pathPhaseSplitBlocks W n).prod (measurePreserving_pathPhaseSplitBlocks W n)
  let e := MeasurableEquiv.arrowProdEquivProdArrow K K I
  have h₂ := (measurePreserving_arrowProdEquivProdArrow K K I (fun _ ↦ ν) (fun _ ↦ ν)).symm e
  let f (p : K × K) := ((directionLengthSq p.1,directionLengthSq p.2),gaussianBlockPairRelativeAngle W p.1 p.2)
  have hf : Measurable f :=
    ((continuous_directionLengthSq.measurable.comp measurable_fst).prodMk
      (continuous_directionLengthSq.measurable.comp measurable_snd)).prodMk
      (measurable_gaussianBlockPairRelativeAngle W)
  have h₃ := measurePreserving_pi (fun _ : I ↦ ν.prod ν) (fun _ ↦ (γ.prod γ).prod α)
    (f:=fun _ ↦ f) (fun _ ↦ ⟨hf,map_standardGaussianBlockPair_mass_angle W⟩)
  have h₄ := measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) ℂ I (fun _ ↦ γ.prod γ) (fun _ ↦ α)
  have h₅ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ ↦ γ) (fun _ ↦ γ)).prod
    (MeasurePreserving.id (Measure.pi fun _ : I ↦ α))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

theorem pathPhaseBlockAngles_normalized_reference (l r : BandVector (W+2) (n+1)) (hl : l≠0) (hr : r≠0) :
    pathPhaseBlockAngles (fun i ↦ (starRingEnd ℂ) (normalizedGaussianDirection l i))
      (normalizedGaussianDirection r)=pathPhaseRawReferenceAngles l r := by
  have hC (v : Fin (W+2) → ℂ) :
      normalizedGaussianDirection (fun i ↦ (starRingEnd ℂ) (v i)) =
        fun i ↦ (starRingEnd ℂ) (normalizedGaussianDirection v i) := by
    unfold normalizedGaussianDirection
    rw [directionLengthSq_conj]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal]
  funext j
  unfold pathPhaseBlockAngles directionInner
  have hCl : pathPhaseBlockDirection (fun i ↦ (starRingEnd ℂ) (normalizedGaussianDirection l i)) j =
      fun a ↦ (starRingEnd ℂ) (pathPhaseBlockDirection (normalizedGaussianDirection l) j a) :=
    hC (fun a ↦ normalizedGaussianDirection l (j,a))
  rw [hCl,pathPhaseBlockDirection_normalizedGaussianDirection l hl,
    pathPhaseBlockDirection_normalizedGaussianDirection r hr]
  simp only [Complex.conj_conj,pathPhaseRawReferenceAngles,gaussianBlockPairRelativeAngle,pathPhaseBlockDirection]

end NHBandPoisson
