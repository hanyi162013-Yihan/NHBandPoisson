module

public import NHBandPoisson.OpenBondEventProjection
public import NHBandPoisson.OpenBondEventEntryLog
public import NHBandPoisson.SphereTwoSidedLog

/-! The log Frobenius norm of an off-diagonal Green block has a uniform
upper bound on every event determined by the ambient bond sizes. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n r : ℕ}

noncomputable def openBondEventBlockLogBound (j : Fin W) : ℝ :=
  3*(scalarGaussianInverseBound W (1/2)).toReal+Real.log 2+
    (Real.log (Real.sqrt (W : ℝ))-2*sphereCoordinateLog j)

set_option maxHeartbeats 600000 in
theorem openBondEvent_logIntervalBlock_le (hW : 0<W) (z : ℂ)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S)
    (s : ℕ) (hr : s+r≤n+1) (b c : Fin r) (hbc : b≠c) (j : Fin W) :
    let μ := openMatrixLaw W (n+1)
    let P := shiftedPrincipalSubmatrix (boxIntervalSiteEmbedding W s hr) z
    let F (A : BandMatrix W (n+1)) := Real.log (Real.sqrt (matrixSquareMass (extractBlock (P A)⁻¹ b c)))
    Integrable F (μ.restrict S) ∧
      (∫ A in S, F A ∂μ) ≤ openBondEventBlockLogBound j*(μ S).toReal := by
  intro μ P F
  let ν := μ.restrict S
  let σ := kernelSphereLaw (Fin W)
  let ξ := σ.prod σ
  let X := (Fin W → ℂ) × (Fin W → ℂ)
  let Y := BandMatrix W (n+1)
  let e := boxIntervalSiteEmbedding W s hr
  let M (A : Y) := extractBlock (P A)⁻¹ b c
  let f (A : Y) := Real.log ‖M A j j‖
  let H (p : X × Y) := twoSidedDirectionLog (M p.2) p.1.1 p.1.2
  have hM : Measurable M := (measurable_extractBlock W b c).comp
    (measurable_complexMatrixInverse.comp (continuous_shiftedPrincipalSubmatrix e z).measurable)
  have hf : Measurable f := Real.measurable_log.comp (hM.eval_matrix (i := j) (j := j)).norm
  have hF : Measurable F := Real.measurable_log.comp
    (Real.continuous_sqrt.measurable.comp (measurable_matrixSquareMass.comp hM))
  have hH : Measurable H := by
    have hV : Measurable (fun p : X × Y ↦ M p.2 *ᵥ p.1.2) :=
      (continuous_fst.matrix_mulVec continuous_snd).measurable.comp
        ((hM.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    exact Real.measurable_log.comp
      (continuous_directionInner.measurable.comp ((measurable_fst.comp measurable_fst).prodMk hV)).norm
  obtain ⟨hfi,hfb⟩ := openBondEvent_logIntervalEntry_le hW z S hS s hr (b,j) (c,j)
  change Integrable f ν at hfi
  let : Nonempty (Fin W) := ⟨j⟩
  have hLen : ∀ᵐ p ∂ξ, directionLengthSq p.1=1 ∧ directionLengthSq p.2=1 := by
    have h₁ := (measurePreserving_fst (μ := σ) (ν := σ)).quasiMeasurePreserving.ae
      (ae_kernelSphereLaw_length_eq_one (I := Fin W))
    have h₂ := (measurePreserving_snd (μ := σ) (ν := σ)).quasiMeasurePreserving.ae
      (ae_kernelSphereLaw_length_eq_one (I := Fin W))
    exact h₁.and h₂
  have hTransport : ∀ᵐ p ∂ξ, ∃ T : Y → Y, MeasurePreserving T ν ν ∧
      (fun A ↦ H (p,A))=ᵐ[ν] fun A ↦ f (T A) := by
    filter_upwards [hLen] with p hp
    obtain ⟨T,hT,h⟩ := openBondEvent_directionInner_resolvent_ae_eq_comp hW z S hS s hr b c hbc j
      p.1 p.2 hp.1 hp.2
    refine ⟨T,hT,?_⟩
    filter_upwards [h] with A hA
    exact congrArg (fun t : ℂ ↦ Real.log ‖t‖) hA
  have hAbs : ∀ᵐ p ∂ξ, (∫⁻ A, ENNReal.ofReal ‖H (p,A)‖ ∂ν) =
      ∫⁻ A, ENNReal.ofReal ‖f A‖ ∂ν := by
    filter_upwards [hTransport] with p hp
    obtain ⟨T,hT,he⟩ := hp
    calc
      _ = ∫⁻ A, ENNReal.ofReal ‖f (T A)‖ ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [he] with A hA
        exact congrArg (fun t : ℝ ↦ ENNReal.ofReal ‖t‖) hA
      _ = _ := hT.lintegral_comp (ENNReal.measurable_ofReal.comp hf.norm)
  have hHI : Integrable H (ξ.prod ν) := by
    refine ⟨hH.aestronglyMeasurable,?_⟩
    have hN : Measurable (fun p : X × Y ↦ ENNReal.ofReal ‖H p‖) := ENNReal.measurable_ofReal.comp hH.norm
    rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hN.aemeasurable,
      lintegral_congr_ae hAbs,lintegral_const,measure_univ,mul_one]
    exact (hasFiniteIntegral_iff_norm f).mp hfi.hasFiniteIntegral
  have hMean : (∫ p, H p ∂ξ.prod ν)=(∫ A, f A ∂ν) := by
    have hEq : ∀ᵐ p ∂ξ, (∫ A, H (p,A) ∂ν)=∫ A, f A ∂ν := by
      filter_upwards [hTransport] with p hp
      obtain ⟨T,hT,he⟩ := hp
      rw [integral_congr_ae he]
      have h : (∫ A, f A ∂ν.map T)=(∫ A, f (T A) ∂ν) :=
        integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable
      rw [hT.map_eq] at h
      exact h.symm
    rw [integral_prod H hHI,integral_congr_ae hEq,integral_const]
    simp [Measure.real]
  let C := Real.log (Real.sqrt (W : ℝ))-2*sphereCoordinateLog j
  let g (A : Y) := ∫ p : X, H (p,A) ∂ξ
  have hgi : Integrable g ν := hHI.integral_prod_right
  have hMP : MeasurePreserving (fun A : Y ↦ A.submatrix e e) μ (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  have hNZ : ∀ᵐ A ∂ν, M A j j≠0 :=
    ae_restrict_of_ae (hMP.quasiMeasurePreserving.ae (ae_openResolventEntry_ne_zero hW z (b,j) (c,j)))
  have hBounds : ∀ᵐ A ∂ν, f A≤F A ∧ F A≤g A+C := by
    filter_upwards [hNZ,hHI.prod_left_ae] with A hA hi
    have hNorm : ‖M A j j‖≤Real.sqrt (matrixSquareMass (M A)) :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (matrixSquareMass_nonneg _)]; exact norm_sq_le_matrixSquareMass _ j j)
    have hMass := (sq_pos_of_pos (norm_pos_iff.mpr hA)).trans_le (norm_sq_le_matrixSquareMass (M A) j j)
    exact ⟨Real.log_le_log (norm_pos_iff.mpr hA) hNorm,log_sqrt_matrixSquareMass_le_twoSidedDirection j
      (M A) hMass hi⟩
  have hgC : Integrable (fun A ↦ g A+C) ν := hgi.add (integrable_const C)
  have hFI : Integrable F ν := by
    refine (hfi.norm.add hgC.norm).mono' hF.aestronglyMeasurable ?_
    filter_upwards [hBounds] with A hA
    change ‖F A‖≤‖f A‖+‖g A+C‖
    simp only [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (f A),abs_nonneg (g A+C)],
      by linarith [le_abs_self (g A+C),abs_nonneg (f A)]⟩
  refine ⟨hFI,?_⟩
  calc
    _ ≤ ∫ A, g A+C ∂ν := integral_mono_ae hFI hgC (hBounds.mono fun A hA ↦ hA.2)
    _ = (∫ A, f A ∂ν)+C*(μ S).toReal := by
      rw [integral_add hgi (integrable_const C),integral_const,Measure.real,
        show ν Set.univ=μ S from Measure.restrict_apply_univ S,smul_eq_mul,mul_comm (μ S).toReal C]
      have he : (∫ A, g A ∂ν)=(∫ p, H p ∂ξ.prod ν) := (integral_prod_symm H hHI).symm
      rw [he,hMean]
    _ ≤ _ := by
      unfold openBondEventBlockLogBound
      change _ ≤ (3*(scalarGaussianInverseBound W (1/2)).toReal+Real.log 2+C)*(μ S).toReal
      rw [add_mul]
      exact add_le_add hfb le_rfl

end NHBandPoisson
