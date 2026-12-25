module

public import NHBandPoisson.EigenvalueCompanionMark
public import NHBandPoisson.OpenPencilPhysicalRegularity
public import NHBandPoisson.BandPencilAnalyticEstimate

/-! The marked row companion density is dominated by the expected
companion count for the ordinary path with an independent row. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Polynomial Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def expectedOpenPencilCompanionCountAt (i : Site W ℓ) (z : ℂ) (r : ℝ) : ℝ≥0∞ :=
  let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
  ∫⁻ A, ∫⁻ y, (bandPencilCompanionCount A i (embeddedGaussianRow e y) z r:ℝ≥0∞)
    ∂Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W) ∂openMatrixLaw W ℓ

set_option maxHeartbeats 1600000 in
private theorem gaussianRowMarkedIntensity_companions_le
    {J : Type*} [Fintype J] [DecidableEq J] (hW : 0<W)
    (A : BandMatrix W ℓ) (i : Site W ℓ) (e : J ↪ Site W ℓ) (j : J) (hj : e j=i)
    (z : ℂ) (r : ℝ) (hA : ∀ k, A i k=0)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det≠0)
    (hSep : let b (k : J) := pinnedRowCandidate A z i (e k)
      ∀ᵐ x ∂Measure.pi (fun _ : J ↦ entryLaw W),
        (addGaussianRow A i e (gaussianRowAtAction b z x)).charpoly.Separable)
    (hCopr : ∀ᵐ x ∂Measure.pi (fun _ : J ↦ entryLaw W),
      let X := addGaussianRow A i e x
      IsCoprime X.charpoly (principalMinor X i).charpoly) :
    gaussianRowMarkedIntensity W A z i e (eigenvalueCompanionMark r)≤
      ENNReal.ofReal (4/Real.pi)*
        ∫⁻ x, ∫⁻ y, (bandPencilCompanionCount (addGaussianRow A i e x) i
          (embeddedGaussianRow e y) z r:ℝ≥0∞) ∂Measure.pi (fun _ : J ↦ entryLaw W)
        ∂Measure.pi (fun _ : J ↦ entryLaw W) := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let ν := Measure.pi (fun _ : J ↦ entryLaw W)
  let b (k : J) := pinnedRowCandidate A z i (e k)
  let C := bandPencilFullRootCount A i e z z (2*r)
  let F (x y : J → ℂ) :=
    (bandPencilCompanionCount (addGaussianRow A i e x) i (embeddedGaussianRow e y) z r:ℝ≥0∞)
  have hσ : 0<σ := by unfold σ; positivity
  have hν : ν=Measure.pi (fun _ : J ↦ circularGaussian σ) := by
    simp only [ν,σ,entryLaw_eq_circularGaussian]
  have hb : ∃ k, b k≠0 := ⟨j,by simp [b,hj]⟩
  have hSep' := hν ▸ hSep
  have hG := bandPencil_controls_physical_fullRootCount hσ A i e z z (2*r) hz hb hSep'
  rw [← hν] at hG
  have hAres : pinnedRowResidual A z i=-z := by
    rw [pinnedRowResidual_eq_action_sub]
    simp [Matrix.mulVec,dotProduct,hA]
  have hResidual (x : J → ℂ) :
      pinnedRowResidual (addGaussianRow A i e x) z i = gaussianRowAction b x-z := by
    rw [pinnedRowResidual_addGaussianRow,hAres,sub_eq_add_neg]
  have hN : ∀ᵐ x ∂ν, gaussianRowAction b x-z≠0 := by
    rw [hν]
    filter_upwards [ae_pinnedRowResidual_addGaussianRow_ne_zero A z i e ⟨j,hj⟩ hσ] with x hx
    simpa only [hResidual] using hx
  have hSample : (∫⁻ p, C (gaussianPencilRow b z p) ∂ν.prod ν)≤
      ∫⁻ x, ∫⁻ y, F x y ∂ν ∂ν := by
    refine (lintegral_prod_le (fun p ↦ C (gaussianPencilRow b z p))).trans ?_
    apply lintegral_mono_ae
    filter_upwards [hN,hCopr] with x hx hxC
    let X := addGaussianRow A i e x
    have hDet : (shiftedDetPolynomial X).eval z≠0 := by
      have hMinor : (principalMinor (shiftedBandMatrix X z) i).det≠0 := by
        simpa only [X,shiftedPrincipalMinor_addGaussianRow] using hz
      rw [eval_shiftedDetPolynomial,det_shiftedBandMatrix_eq_residual_mul_minor X z i hMinor]
      exact mul_ne_zero (by simpa only [X,hResidual] using hx) hMinor
    have hY : ∀ᵐ y ∂ν, ∀ w, (shiftedDetPolynomial X).eval w=0 →
        (rowReplacementDetPolynomial X i (embeddedGaussianRow e y)).eval w≠0 := by
      rw [hν]
      exact ae_rowReplacementDetPolynomial_ne_zero_at_spectrum hσ X i e j hj
        (fun w hw ↦ shiftedPrincipalMinor_det_ne_zero_at_root_of_coprime X i hxC hw)
    apply lintegral_mono_ae
    filter_upwards [hY] with y hy
    exact bandPencilFullRootCount_le_sampledCompanionCount A i e x y z r hA hz hDet (Or.inl hx) hy
  have hI : gaussianRowMarkedIntensity W A z i e (eigenvalueCompanionMark r)=
      ENNReal.ofReal Real.pi⁻¹*
        (ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(gaussianRowActionVariance σ b:ℝ))))*
          ∫⁻ x, C (1,gaussianRowAtAction b z x) ∂ν) := by
    unfold gaussianRowMarkedIntensity gaussianRowSpectralVariance
    simp_rw [← bandPencilFullRootCount_one_eq_eigenvalueCompanionMark]
    change ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(gaussianRowActionVariance σ b:ℝ)))/Real.pi)*_ = _
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm (ENNReal.ofReal (Real.exp _)),mul_assoc]
  rw [hI]
  calc
    _ ≤ ENNReal.ofReal Real.pi⁻¹*(4*(∫⁻ p, C (gaussianPencilRow b z p) ∂ν.prod ν)) :=
      mul_le_mul_of_nonneg_left hG zero_le
    _ ≤ ENNReal.ofReal Real.pi⁻¹*(4*(∫⁻ x, ∫⁻ y, F x y ∂ν ∂ν)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSample zero_le) zero_le
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity : 0≤Real.pi⁻¹)]
      rw [mul_comm Real.pi⁻¹,← div_eq_mul_inv]

set_option maxHeartbeats 1650000 in
theorem ae_openRowMarkedCompanionDensity_le (hW : 0<W) (i : Site W ℓ) (r : ℝ) :
    ∀ᵐ z : ℂ ∂volume,
      boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r) z ≤
        ENNReal.ofReal (4/Real.pi)*expectedOpenPencilCompanionCountAt i z r := by
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
  let ρ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let ν := Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)
  let μ := openMatrixLaw W ℓ
  let R := assembleSplitBoxRow P i
  have hMP : MeasurePreserving R (ρ.prod ν) μ :=
    ⟨(continuous_assembleSplitBoxRow P i).measurable,(openMatrixLaw_eq_map_splitBoxRow W ℓ i).symm⟩
  have hC := Measure.ae_ae_of_ae_prod (hMP.quasiMeasurePreserving.ae
    (ae_openCharpoly_coprime_principalMinors (ℓ := ℓ) hW))
  filter_upwards [ae_ae_openPencilPhysical_separable hW i] with z hS
  have hDet : ∀ᵐ x ∂ρ, (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) z) i).det≠0 := by
    apply ae_boxRowExterior_minor_ne_zero P z i
    rw [← openMatrixLaw_eq_map_splitBoxRow]
    exact ae_openShiftedPrincipalMinor_ne_zero hW z i
  let j : OpenRowColumns i := ⟨i,Or.inl rfl⟩
  let F (A : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) :=
    (bandPencilCompanionCount A i (embeddedGaussianRow e y) z r:ℝ≥0∞)
  let G (A : BandMatrix W ℓ) := ∫⁻ y, F A y ∂ν
  let T (p : BandMatrix W ℓ × (OpenRowColumns i → ℂ)) : (BandMatrix W ℓ × BandVector W ℓ) × ℂ :=
    ((p.1,embeddedGaussianRow e p.2),z)
  let H (p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ) := bandPencilCompanionCount p.1.1 i p.1.2 p.2 r
  have hT : Measurable T :=
    (measurable_fst.prodMk ((measurable_embeddedGaussianRow e).comp measurable_snd)).prodMk measurable_const
  have hH : Measurable H := measurable_bandPencilCompanionCount i r
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p ↦ ((H ∘ T) p:ℝ≥0∞))
    exact (Measurable.of_discrete (f := fun k : ℕ ↦ (k:ℝ≥0∞))).comp (hH.comp hT)
  have hG : Measurable G := hF.lintegral_prod_right
  have hGR : Measurable (fun p ↦ G (R p)) := hG.comp hMP.measurable
  have hEq : expectedOpenPencilCompanionCountAt i z r=∫⁻ x, ∫⁻ v, G (R (x,v)) ∂ν ∂ρ := by
    change (∫⁻ A, G A ∂μ)=_
    rw [← hMP.map_eq,lintegral_map hG hMP.measurable,lintegral_prod _ hGR.aemeasurable]
  rw [hEq]
  change (∫⁻ x, gaussianRowMarkedIntensity W (assembleBoxRowExterior P i x) z i e
    (eigenvalueCompanionMark r) ∂ρ)≤_
  rw [← lintegral_const_mul _ hGR.lintegral_prod_right]
  apply lintegral_mono_ae
  filter_upwards [hS,hC,hDet] with x hx hCx hxD
  let A := assembleBoxRowExterior P i x
  have hA (k : Site W ℓ) : A i k=0 := by simp [A,assembleBoxRowExterior]
  have hC' : ∀ᵐ v ∂ν, IsCoprime (addGaussianRow A i e v).charpoly
      (principalMinor (addGaussianRow A i e v) i).charpoly := by
    filter_upwards [hCx] with v hv
    exact hv i
  exact gaussianRowMarkedIntensity_companions_le hW A i e j rfl z r hA hxD hx hC'

end NHBandPoisson
