module

public import NHBandPoisson.OpenBondEventDiagonalLog
public import NHBandPoisson.ScalarMinorResolventIdentity
public import NHBandPoisson.OpenResolventLogIntegrable

/-! A uniform upper bound for the signed log of any entry on an
interval, even on events defined by the ambient bond sizes. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W n r : ℕ}

theorem openBondEvent_logIntervalEntry_le (hW : 0<W) (z : ℂ)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S)
    (s : ℕ) (hr : s+r≤n+1) (i j : Site W r) :
    let μ := openMatrixLaw W (n+1)
    let P := shiftedPrincipalSubmatrix (boxIntervalSiteEmbedding W s hr) z
    Integrable (fun A ↦ Real.log ‖(P A)⁻¹ i j‖) (μ.restrict S) ∧
      (∫ A in S, Real.log ‖(P A)⁻¹ i j‖ ∂μ) ≤
        (3*(scalarGaussianInverseBound W (1/2)).toReal+Real.log 2)*(μ S).toReal := by
  intro μ P
  let e := boxIntervalSiteEmbedding W s hr
  let ν := μ.restrict S
  let B := (scalarGaussianInverseBound W (1/2)).toReal
  have hB : 0≤B := ENNReal.toReal_nonneg
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hμ : 0≤(μ S).toReal := ENNReal.toReal_nonneg
  let T (A : BandMatrix W (n+1)) := A.submatrix e e
  have hT : MeasurePreserving T μ (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  let F (u v : Site W r) (A : BandMatrix W (n+1)) := Real.log ‖(P A)⁻¹ u v‖
  let f (u v : Site W r) (A : BandMatrix W r) := Real.log ‖(shiftedBandMatrix A z)⁻¹ u v‖
  have hf (u v) : Measurable (f u v) := Real.measurable_log.comp
    (((measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable).eval_matrix
      (i := u) (j := v)).norm)
  have hF (u v) : Measurable (F u v) := (hf u v).comp hT.measurable
  have hInt (u v) : Integrable (F u v) ν := by
    have hM : Integrable (f u v) (μ.map T) := by
      rw [hT.map_eq]
      exact integrable_log_openResolventEntry hW z u v
    exact ((integrable_map_measure (hf u v).aestronglyMeasurable hT.measurable.aemeasurable).mp hM).mono_measure
      Measure.restrict_le_self
  refine ⟨hInt i j,?_⟩
  by_cases hij : i=j
  · subst j
    obtain ⟨hFi,hBi⟩ := integral_logPlusNorm_openScalarDiag_restrict_le hW S hS e i z
    calc
      _ ≤ ∫ A, logPlusNorm ((P A)⁻¹ i i) ∂ν :=
        integral_mono_ae (hInt i i) hFi (Filter.Eventually.of_forall fun _ ↦ log_le_logPlusNorm _)
      _ ≤ B*(μ S).toReal := hBi
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hμ
  · let j' : {u : Site W r // u≠i} := ⟨j,fun he ↦ hij he.symm⟩
    let e' := (Function.Embedding.subtype (fun u : Site W r ↦ u≠i)).trans e
    let dI (A : BandMatrix W (n+1)) := logPlusNorm ((P A)⁻¹ i i)
    let dJ (A : BandMatrix W (n+1)) := logPlusNorm ((P A)⁻¹ j j)
    let dM (A : BandMatrix W (n+1)) := logPlusNorm ((shiftedPrincipalSubmatrix e' z A)⁻¹ j' j')
    obtain ⟨hdi,hBi⟩ := integral_logPlusNorm_openScalarDiag_restrict_le hW S hS e i z
    obtain ⟨hdj,hBj⟩ := integral_logPlusNorm_openScalarDiag_restrict_le hW S hS e j z
    obtain ⟨hdm,hBm⟩ := integral_logPlusNorm_openScalarDiag_restrict_le hW S hS e' j' z
    have hDet := ae_openScalarPrincipalSubmatrix_det_ne_zero hW e i z
    have hN (u v : Site W r) : ∀ᵐ A ∂μ, (P A)⁻¹ u v≠0 :=
      hT.quasiMeasurePreserving.ae (ae_openResolventEntry_ne_zero hW z u v)
    have hGe : ∀ᵐ A ∂ν, F i j A+F j i A≤dI A+dJ A+dM A+Real.log 2 := by
      filter_upwards [ae_restrict_of_ae hDet,ae_restrict_of_ae (hN i j),ae_restrict_of_ae (hN j i)] with A hAD hU hV
      let G := (P A)⁻¹
      let D := (scalarPrincipalMinor (P A) i)⁻¹
      have hID : G j i*G i j=G i i*(G j j-D j' j') :=
        inv_entry_mul_eq_minor_difference (P A) i j' j' hAD.1 hAD.2
      have hX : G j i*G i j≠0 := mul_ne_zero hV hU
      have hII : G i i≠0 := fun he ↦ hX (by rw [hID,he,zero_mul])
      have hD : G j j-D j' j'≠0 := fun he ↦ hX (by rw [hID,he,mul_zero])
      have hMinor : D j' j'=(shiftedPrincipalSubmatrix e' z A)⁻¹ j' j' := by
        change (scalarPrincipalMinor (shiftedPrincipalSubmatrix e z A) i)⁻¹ j' j'=_
        rw [scalarPrincipalMinor_shiftedPrincipalSubmatrix]
      have hl : Real.log ‖G i j‖+Real.log ‖G j i‖ =
          Real.log ‖G i i‖+Real.log ‖G j j-D j' j'‖ := by
        rw [add_comm (Real.log ‖G i j‖),← Real.log_mul (norm_ne_zero_iff.mpr hV) (norm_ne_zero_iff.mpr hU),
          ← norm_mul,hID,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hII) (norm_ne_zero_iff.mpr hD)]
      have h1 := log_le_logPlusNorm (G i i)
      have h3 := (log_le_logPlusNorm (G j j-D j' j')).trans
        (by simpa [sub_eq_add_neg] using logPlusNorm_add_le (G j j) (-(D j' j')))
      change Real.log ‖G i j‖+Real.log ‖G j i‖ ≤
        logPlusNorm (G i i)+logPlusNorm (G j j)+
          logPlusNorm ((shiftedPrincipalSubmatrix e' z A)⁻¹ j' j')+Real.log 2
      rw [← hMinor,hl]
      linarith
    have hSwap : (∫ A, F i j A ∂ν)=(∫ A, F j i A ∂ν) := by
      have hInv : MeasurePreserving Matrix.transpose ν ν := hS.measurePreserving_transpose
      calc
        _ = ∫ A, F i j Aᵀ ∂ν := by
          have he : (∫ A, F i j A ∂ν.map Matrix.transpose)=(∫ A, F i j Aᵀ ∂ν) :=
            integral_map hInv.measurable.aemeasurable (hF i j).aestronglyMeasurable
          rw [hInv.map_eq] at he
          exact he
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with A
          have ht : P Aᵀ=(P A)ᵀ := by
            change shiftedBandMatrix (T A)ᵀ z=(shiftedBandMatrix (T A) z)ᵀ
            exact shiftedBandMatrix_transpose _ _
          unfold F
          rw [ht,← Matrix.transpose_nonsing_inv,Matrix.transpose_apply]
    let c (A : BandMatrix W (n+1)) := Real.log 2
    have hConst : Integrable c ν := integrable_const _
    change Integrable dI ν at hdi
    change Integrable dJ ν at hdj
    change Integrable dM ν at hdm
    change (∫ A, dI A ∂ν)≤B*(μ S).toReal at hBi
    change (∫ A, dJ A ∂ν)≤B*(μ S).toReal at hBj
    change (∫ A, dM A ∂ν)≤B*(μ S).toReal at hBm
    have hBoth := integral_mono_ae ((hInt i j).add (hInt j i)) (((hdi.add hdj).add hdm).add hConst) hGe
    have hSum : (∫ A, F i j A ∂ν)+(∫ A, F j i A ∂ν) ≤
        (∫ A, dI A ∂ν)+(∫ A, dJ A ∂ν)+(∫ A, dM A ∂ν)+Real.log 2*(μ S).toReal := by
      calc
        _ = ∫ A, (F i j+F j i) A ∂ν := (integral_add (hInt i j) (hInt j i)).symm
        _ ≤ ∫ A, (dI+dJ+dM+c) A ∂ν := hBoth
        _ = (∫ A, (dI+dJ+dM) A ∂ν)+(∫ A, c A ∂ν) :=
          integral_add ((hdi.add hdj).add hdm) hConst
        _ = (∫ A, (dI+dJ) A ∂ν)+(∫ A, dM A ∂ν)+(∫ A, c A ∂ν) := by
          congr 1
          exact integral_add (hdi.add hdj) hdm
        _ = ((∫ A, dI A ∂ν)+(∫ A, dJ A ∂ν))+(∫ A, dM A ∂ν)+(∫ A, c A ∂ν) := by
          congr 2
          exact integral_add hdi hdj
        _ = _ := by
          unfold c
          rw [integral_const,Measure.real,show ν Set.univ=μ S from Measure.restrict_apply_univ S,smul_eq_mul,mul_comm]
    rw [← hSwap] at hSum
    change (∫ A, F i j A ∂ν)≤(3*B+Real.log 2)*(μ S).toReal
    nlinarith [mul_nonneg hB hμ,mul_nonneg h2 hμ]

end NHBandPoisson
