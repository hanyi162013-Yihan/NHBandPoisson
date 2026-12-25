module

public import NHBandPoisson.DenseGaussianBox

/-! Uniform fractional moments of a Gaussian diagonal block plus an
arbitrary deterministic Schur-complement shift. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {w d ℓ : ℕ}

theorem measurable_denseShiftedInverseColumnMoment (M : BandMatrix d ℓ) (i : Site d ℓ) (p : ℝ) :
    Measurable (fun A : BandMatrix d ℓ ↦
      ENNReal.ofReal ((restrictedMass Finset.univ ((M+A)⁻¹.col i))^p)) := by
  apply ENNReal.measurable_ofReal.comp
  apply (measurable_realRpow_const p).comp
  unfold restrictedMass
  apply Finset.measurable_fun_sum
  intro j _
  have hA : Measurable (fun A : BandMatrix d ℓ ↦ (M+A)⁻¹) :=
    measurable_complexMatrixInverse.comp (continuous_const.add continuous_id).measurable
  exact ((hA.eval_matrix (i := j) (j := i)).norm.pow_const 2)

theorem lintegral_denseShiftedInverseColumnMoment_le (hw : 0<w) (M : BandMatrix d ℓ)
    (i : Site d ℓ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ A, ENNReal.ofReal ((restrictedMass Finset.univ ((M+A)⁻¹.col i))^p) ∂denseBoxLaw w d ℓ) ≤
      ENNReal.ofReal ((1+(1-p)⁻¹)*(3*(w : ℝ))^p) := by
  let P := fullBoxSupport d ℓ
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw w)
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw w)
  let F (A : BandMatrix d ℓ) :=
    ENNReal.ofReal ((restrictedMass Finset.univ ((M+A)⁻¹.col i))^p)
  let σ : ℝ≥0 := (6*(w : ℝ≥0))⁻¹
  let C := ENNReal.ofReal ((1+(1-p)⁻¹)*(3*(w : ℝ))^p)
  have hF : Measurable F := measurable_denseShiftedInverseColumnMoment M i p
  have hG : Measurable (fun x ↦ F (assembleSplitBoxRow P i x)) :=
    hF.comp (continuous_assembleSplitBoxRow P i).measurable
  have hσ : 0<σ := by unfold σ; positivity
  have hS : (2*(σ : ℝ))⁻¹=3*(w : ℝ) := by
    unfold σ
    push_cast
    have hW : (w : ℝ)≠0 := by positivity
    field_simp
    ring
  change (∫⁻ A, F A ∂denseBoxLaw w d ℓ)≤C
  rw [denseBoxLaw_eq_map_splitBoxRow w d ℓ i,lintegral_map hF (continuous_assembleSplitBoxRow P i).measurable,
    lintegral_prod _ hG.aemeasurable]
  calc
    _ ≤ ∫⁻ _x, C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_denseBoxExterior_shiftedMinor_ne_zero hw i M] with x hx
      let A := M+assembleBoxRowExterior P i x
      let e := Function.Embedding.subtype (fun j : Site d ℓ ↦ P (i,j))
      let v := pinnedRowCandidate A 0 i
      let U := ∑ j : BoxRowColumns P i, ‖v (e j)‖^2
      have hI : i∈Set.range e := ⟨⟨i,trivial⟩,rfl⟩
      have hA : (principalMinor (shiftedBandMatrix A 0) i).det≠0 := by
        change (principalMinor (M+assembleBoxRowExterior P i x) i).det≠0 at hx
        simpa only [A,shiftedBandMatrix,zero_smul,sub_zero] using hx
      have H := lintegral_conditional_resolventColumn_le A 0 i e hI hA Finset.univ hσ hp hp'
      have hEq (y : BoxRowColumns P i → ℂ) :
          shiftedBandMatrix (addGaussianRow A i e y) 0=M+assembleSplitBoxRow P i (x,y) := by
        simp only [shiftedBandMatrix,zero_smul,sub_zero,assembleSplitBoxRow,addGaussianRow,A,e,add_assoc]
      simp_rw [hEq] at H
      change (∫⁻ y, F (assembleSplitBoxRow P i (x,y)) ∂ν)≤C
      have hν : ν = Measure.pi (fun _ : BoxRowColumns P i ↦ circularGaussian σ) := by
        simp only [ν,σ,entryLaw_eq_circularGaussian]
      rw [hν]
      refine H.trans ?_
      have hMass : restrictedMass Finset.univ v=U := by
        unfold restrictedMass U
        simpa only [Finset.subtype_univ,Finset.filter_true,P,fullBoxSupport,e,Function.Embedding.subtype_apply] using
          (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : Site d ℓ ↦ P (i,j))
            (fun j ↦ ‖v j‖^2)).symm
      have hU : 0<U := by
        let j₀ : BoxRowColumns P i := ⟨i,trivial⟩
        have hj : ‖v (e j₀)‖^2≤U :=
          Finset.single_le_sum (f := fun j : BoxRowColumns P i ↦ ‖v (e j)‖^2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
        have hj' : (1 : ℝ)≤U := by simpa only [j₀,e,v,Function.Embedding.subtype_apply,
          pinnedRowCandidate_at_pin,norm_one,one_pow] using hj
        exact zero_lt_one.trans_le hj'
      have hR : restrictedMass Finset.univ v/(2*(σ : ℝ)*U)=3*(w : ℝ) := by
        rw [hMass,← hS]
        field_simp [hU.ne',show (σ : ℝ)≠0 by exact_mod_cast hσ.ne']
      change ENNReal.ofReal ((1+(1-p)⁻¹)*(restrictedMass Finset.univ v/(2*(σ : ℝ)*U))^p)≤C
      rw [hR]
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

/-- The full dense inverse moment has only a factor equal to the number
of columns, uniformly in the deterministic shift. -/
theorem lintegral_denseShiftedInverseSquareMoment_le (hw : 0<w) (M : BandMatrix d ℓ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ A, ENNReal.ofReal ((matrixSquareMass (M+A)⁻¹)^p) ∂denseBoxLaw w d ℓ) ≤
      (Fintype.card (Site d ℓ) : ℝ≥0∞)*ENNReal.ofReal ((1+(1-p)⁻¹)*(3*(w : ℝ))^p) := by
  let f (i : Site d ℓ) (A : BandMatrix d ℓ) :=
    ENNReal.ofReal ((restrictedMass Finset.univ ((M+A)⁻¹.col i))^p)
  let C := ENNReal.ofReal ((1+(1-p)⁻¹)*(3*(w : ℝ))^p)
  calc
    _ ≤ ∫⁻ A, ∑ i : Site d ℓ, f i A ∂denseBoxLaw w d ℓ := by
      apply lintegral_mono
      intro A
      let g (i : Site d ℓ) := restrictedMass Finset.univ ((M+A)⁻¹.col i)
      have hG i : 0≤g i := restrictedMass_nonneg _ _
      have h := real_finset_sum_rpow_le Finset.univ g (fun i _ ↦ hG i) hp hp'.le
      change ENNReal.ofReal ((∑ i, g i)^p)≤∑ i, ENNReal.ofReal ((g i)^p)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hG i) _)]
      exact ENNReal.ofReal_le_ofReal h
    _ = ∑ i : Site d ℓ, ∫⁻ A, f i A ∂denseBoxLaw w d ℓ :=
      lintegral_finsetSum _ (fun i _ ↦ measurable_denseShiftedInverseColumnMoment M i p)
    _ ≤ ∑ _i : Site d ℓ, C := Finset.sum_le_sum (fun i _ ↦ lintegral_denseShiftedInverseColumnMoment_le hw M i hp hp')
    _ = _ := by simp [C]

end NHBandPoisson
