module

public import NHBandPoisson.DenseGaussianBox
public import NHBandPoisson.CircularGaussianMoments

/-! Polynomial moments for the independent Gaussian bonds joining gaps. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace NHBandPoisson

variable {w d ℓ : ℕ}

theorem lintegral_entryLaw_norm_sq (w : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂entryLaw w) =
      ENNReal.ofReal (2*(((6*(w : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) := by
  rw [entryLaw_eq_circularGaussian]
  let σ : ℝ≥0 := (6*(w : ℝ≥0))⁻¹
  have h := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
    (memLp_two_id_circularGaussian σ)
  have hI : Integrable (fun z : ℂ ↦ ‖z‖^2) (circularGaussian σ) := h
  change (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂circularGaussian σ)=_
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun z ↦ sq_nonneg ‖z‖),
    integral_norm_sq_circularGaussian]

theorem measurable_matrixSquareMass {I J : Type*} [Fintype I] [Fintype J] :
    Measurable (matrixSquareMass (I := I) (J := J)) := by
  unfold matrixSquareMass
  exact Finset.measurable_fun_sum _ fun j _ ↦ Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_id.eval_matrix (i := i) (j := j)).norm.pow_const 2)

theorem lintegral_denseBox_matrixSquareMass (w d ℓ : ℕ) :
    (∫⁻ A, ENNReal.ofReal (matrixSquareMass A) ∂denseBoxLaw w d ℓ) =
      (Fintype.card (Site d ℓ) : ℝ≥0∞)^2 *
        ENNReal.ofReal (2*(((6*(w : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) := by
  classical
  let μ := Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport d ℓ) ↦ entryLaw w)
  let f (i j : Site d ℓ) (x : SupportedBoxEntry (fullBoxSupport d ℓ) → ℂ) :=
    ENNReal.ofReal (‖x ⟨(i,j),trivial⟩‖^2)
  have hf (i j : Site d ℓ) : Measurable (f i j) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).norm.pow_const 2)
  let g (A : BandMatrix d ℓ) := ENNReal.ofReal (matrixSquareMass A)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp measurable_matrixSquareMass
  change (∫⁻ A, g A ∂μ.map assembleDenseBox)=_
  rw [lintegral_map hg (continuous_assembleDenseBox d ℓ).measurable]
  calc
    _ = ∫⁻ x, ∑ j : Site d ℓ, ∑ i : Site d ℓ, f i j x ∂μ := by
      apply lintegral_congr
      intro x
      unfold g matrixSquareMass assembleDenseBox f
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    _ = ∑ j : Site d ℓ, ∑ i : Site d ℓ, ∫⁻ x, f i j x ∂μ := by
      rw [lintegral_finsetSum _ (fun j _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ hf i j)]
      apply Finset.sum_congr rfl
      intro j _
      exact lintegral_finsetSum _ (fun i _ ↦ hf i j)
    _ = _ := by
      have hOne (i j : Site d ℓ) : (∫⁻ x, f i j x ∂μ) =
          ENNReal.ofReal (2*(((6*(w : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) := by
        let r : SupportedBoxEntry (fullBoxSupport d ℓ) := ⟨(i,j),trivial⟩
        let g (z : ℂ) := ENNReal.ofReal (‖z‖^2)
        have hg : Measurable g := ENNReal.measurable_ofReal.comp (continuous_id.norm.pow 2).measurable
        change (∫⁻ x, g (x r) ∂μ)=_
        rw [← lintegral_map hg (measurable_pi_apply r)]
        unfold μ
        rw [Measure.pi_map_eval]
        simpa [g] using lintegral_entryLaw_norm_sq w
      simp_rw [hOne]
      simp [pow_two,mul_assoc]

theorem real_rpow_le_one_add {x p : ℝ} (hx : 0≤x) (hp : 0≤p) (hp' : p≤1) :
    x^p≤1+x := by
  by_cases h : x≤1
  · exact (Real.rpow_le_one hx h hp).trans (le_add_of_nonneg_right hx)
  · have h' : 1≤x := le_of_lt (lt_of_not_ge h)
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le h' hp').trans
      (le_add_of_nonneg_left (show (0 : ℝ)≤1 by norm_num))

/-- A square joining bond has a uniform polynomial bound on its
three-halves Frobenius norm moment. -/
theorem lintegral_denseJoiningBond_le (hw : 0<w) {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    (∫⁻ A, ENNReal.ofReal ((matrixSquareMass A)^p) ∂denseBoxLaw w w 1) ≤
      ENNReal.ofReal (2*(w : ℝ)) := by
  have hW : (0 : ℝ)<w := by exact_mod_cast hw
  have hW1 : (1 : ℝ)≤w := by exact_mod_cast (show 1≤w by omega)
  have hσ : 2*(((6*(w : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = 1/(3*(w : ℝ)) := by
    push_cast
    field_simp [hW.ne']
    norm_num
  have hM : Measurable (fun A : BandMatrix w 1 ↦ ENNReal.ofReal (matrixSquareMass A)) :=
    ENNReal.measurable_ofReal.comp measurable_matrixSquareMass
  calc
    _ ≤ ∫⁻ A, 1+ENNReal.ofReal (matrixSquareMass A) ∂denseBoxLaw w w 1 := by
      apply lintegral_mono
      intro A
      have h := real_rpow_le_one_add (matrixSquareMass_nonneg A) hp hp'
      exact (ENNReal.ofReal_le_ofReal h).trans_eq (by rw [ENNReal.ofReal_add zero_le_one (matrixSquareMass_nonneg A)]; simp)
    _ = 1+(w : ℝ≥0∞)^2*ENNReal.ofReal (1/(3*(w : ℝ))) := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_denseBox_matrixSquareMass,hσ]
      simp [Site]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast w,← ENNReal.ofReal_pow (by positivity) 2,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ)≤(w : ℝ)^2),← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h : (w : ℝ)^2*(1/(3*(w : ℝ)))=(w : ℝ)/3 := by field_simp [hW.ne']
      rw [h]
      linarith only [hW1]

end NHBandPoisson
