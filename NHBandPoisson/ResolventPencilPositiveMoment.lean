module

public import NHBandPoisson.ResolventPencilDerivative
public import NHBandPoisson.LeastSingularTail
public import NHBandPoisson.RegressionMoments

/-! A Frobenius moment of the resolvent controls the same fractional
moment of the derivative of the row-resolvent quotient. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

theorem embeddedGaussianRow_apply_of_mem (e : J ↪ Site W ℓ) (y : J → ℂ) (j : J) :
    embeddedGaussianRow e y (e j) = y j := by
  classical
  unfold embeddedGaussianRow
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have he : e k ≠ e j := e.injective.ne hk
    simp [Pi.single_eq_of_ne he.symm]
  · simp

theorem embeddedGaussianRow_apply_of_notMem (e : J ↪ Site W ℓ) (y : J → ℂ)
    {i : Site W ℓ} (hi : i ∉ Set.range e) : embeddedGaussianRow e y i = 0 := by
  classical
  unfold embeddedGaussianRow
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : i ≠ e j := fun he ↦ hi ⟨j,he.symm⟩
  simp [Pi.single_eq_of_ne h]

theorem coordinateSquareMass_embeddedGaussianRow (e : J ↪ Site W ℓ) (y : J → ℂ) :
    coordinateSquareMass (embeddedGaussianRow e y) = coordinateSquareMass y := by
  classical
  unfold coordinateSquareMass
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f := fun i ↦
    ‖embeddedGaussianRow e y i‖^2)]
  · rw [Finset.sum_map]
    simp_rw [embeddedGaussianRow_apply_of_mem]
  · intro i _ hi
    have h : i ∉ Set.range e := by
      intro hi'
      obtain ⟨j,hj⟩ := hi'
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)
    simp [embeddedGaussianRow_apply_of_notMem e y h]

theorem norm_sq_row_vecMul_mul_le (b : BandVector W ℓ) (G : BandMatrix W ℓ) (i : Site W ℓ) :
    ‖(b ᵥ*(G*G)) i‖^2 ≤ coordinateSquareMass b * matrixSquareMass G^2 := by
  let R : Matrix Unit (Site W ℓ) ℂ := fun _ j ↦ b j
  have hR : matrixSquareMass R = coordinateSquareMass b := by
    simp [matrixSquareMass,R,coordinateSquareMass]
  have hOne : ‖(b ᵥ*(G*G)) i‖^2≤matrixSquareMass (R*(G*G)) := by
    change ‖(R*(G*G)) () i‖^2 ≤ _
    unfold matrixSquareMass
    simp only [Finset.univ_unique,Finset.sum_singleton]
    exact Finset.single_le_sum (f := fun j ↦ ‖(R*(G*G)) () j‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ _ := hOne
    _ ≤ matrixSquareMass R * matrixSquareMass (G*G) := matrixSquareMass_mul_le _ _
    _ ≤ _ := by
      rw [hR,pow_two]
      exact mul_le_mul_of_nonneg_left (matrixSquareMass_mul_le _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem lintegral_coordinateSquareMass_circularGaussian (σ : ℝ≥0) :
    (∫⁻ y : J → ℂ, ENNReal.ofReal (coordinateSquareMass y)
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) = ENNReal.ofReal ((Fintype.card J:ℝ)*(2*(σ:ℝ))) := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  have hG (j : J) : Measurable (fun y : J → ℂ ↦ ENNReal.ofReal (‖y j‖^2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_apply j).norm.pow 2).measurable
  have hEach (j : J) :
      (∫⁻ y : J → ℂ, ENNReal.ofReal (‖y j‖^2) ∂μ) = ENNReal.ofReal (2*(σ:ℝ)) := by
    have hF : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖^2)) :=
      ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable
    have hP := (measurePreserving_eval (μ := fun _ : J ↦ circularGaussian σ) j).lintegral_comp hF
    change (∫⁻ y : J → ℂ, ENNReal.ofReal (‖y j‖^2) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂circularGaussian σ at hP
    have hI : Integrable (fun z : ℂ ↦ ‖z‖^2) (circularGaussian σ) :=
      (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
        (memLp_two_id_circularGaussian σ)
    rw [hP, ← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun z ↦ sq_nonneg ‖z‖), integral_norm_sq_circularGaussian]
  unfold coordinateSquareMass
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun (_ : J) _ ↦ sq_nonneg _)]
  rw [lintegral_finsetSum _ (fun j _ ↦ hG j)]
  change (∑ j, ∫⁻ y : J → ℂ, ENNReal.ofReal (‖y j‖^2) ∂μ) = _
  simp_rw [hEach]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : J) _ ↦ by positivity)]
  simp [nsmul_eq_mul]

private theorem lintegral_coordinateSquareMass_rpow_le (σ : ℝ≥0)
    {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    (∫⁻ y : J → ℂ, ENNReal.ofReal ((coordinateSquareMass y)^p)
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) ≤
        ENNReal.ofReal (1+(Fintype.card J:ℝ)*(2*(σ:ℝ))) := by
  have hM : Measurable (fun y : J → ℂ ↦ ENNReal.ofReal (coordinateSquareMass y)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).norm.pow 2).measurable
  have hPoint (y : J → ℂ) : ENNReal.ofReal ((coordinateSquareMass y)^p)≤
      1+ENNReal.ofReal (coordinateSquareMass y) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hm : 0≤coordinateSquareMass y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases h : 1≤coordinateSquareMass y
    · exact (Real.rpow_le_self_of_one_le h hp').trans (by linarith)
    · exact (Real.rpow_le_one hm (le_of_not_ge h) hp.le).trans (by linarith)
  calc
    _ ≤ ∫⁻ y : J → ℂ, 1+ENNReal.ofReal (coordinateSquareMass y)
        ∂Measure.pi (fun _ : J ↦ circularGaussian σ) := lintegral_mono hPoint
    _ = _ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_coordinateSquareMass_circularGaussian, ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_one]

set_option maxHeartbeats 1200000 in
/-- The derivative's (q)-th moment costs one (q)-th power of the
squared Frobenius mass and one moment of the fresh Gaussian row. -/
theorem lintegral_resolventPencil_deriv_positivePower_le
    (μ : Measure (BandMatrix W ℓ)) (σ : ℝ≥0) (z : ℂ)
    (hDet : ∀ᵐ A ∂μ, (shiftedBandMatrix A z).det≠0)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) {q : ℝ} (hq : 0<q) (hq' : q≤2) :
    (∫⁻ A, ∫⁻ y, ENNReal.ofReal
      (‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖^q)
        ∂Measure.pi (fun _ : J ↦ circularGaussian σ) ∂μ) ≤
      ENNReal.ofReal (1+(Fintype.card J:ℝ)*(2*(σ:ℝ))) *
        ∫⁻ A, squareMassPower q (shiftedBandMatrix A z)⁻¹ ∂μ := by
  let ν := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let H (A : BandMatrix W ℓ) := squareMassPower q (shiftedBandMatrix A z)⁻¹
  let F (y : J → ℂ) := ENNReal.ofReal ((coordinateSquareMass y)^(q/2))
  let C := ENNReal.ofReal (1+(Fintype.card J:ℝ)*(2*(σ:ℝ)))
  have hH : Measurable H :=
    (measurable_squareMassPower q).comp
      (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((measurable_realRpow_const (q/2)).comp
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).norm.pow 2).measurable)
  change _ ≤ C * ∫⁻ A, H A ∂μ
  rw [← lintegral_const_mul _ hH]
  apply lintegral_mono_ae
  filter_upwards [hDet] with A hA
  let G := (shiftedBandMatrix A z)⁻¹
  have hPoint (y : J → ℂ) :
      ENNReal.ofReal (‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) z‖^q)≤F y*H A := by
    rw [(hasDerivAt_rowResolventQuotient i (embeddedGaussianRow e y) hA).deriv]
    let s := ‖((embeddedGaussianRow e y) ᵥ*(G*G)) i‖
    have hSq := norm_sq_row_vecMul_mul_le (embeddedGaussianRow e y) G i
    rw [coordinateSquareMass_embeddedGaussianRow] at hSq
    have hS : 0≤s := norm_nonneg _
    have hMass : 0≤coordinateSquareMass y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hMat : 0≤matrixSquareMass G := matrixSquareMass_nonneg _
    have hReal : s^q ≤ (coordinateSquareMass y)^(q/2) * (matrixSquareMass G)^q := by
      calc
        _ = (s^2)^(q/2) := by
          rw [← Real.rpow_natCast_mul hS 2, show ((2:ℕ):ℝ)*(q/2)=q by ring]
        _ ≤ (coordinateSquareMass y*(matrixSquareMass G)^2)^(q/2) :=
          Real.rpow_le_rpow (sq_nonneg _) hSq (by positivity)
        _ = _ := by
          rw [Real.mul_rpow hMass (sq_nonneg _), ← Real.rpow_natCast_mul hMat 2,
            show ((2:ℕ):ℝ)*(q/2)=q by ring]
    change ENNReal.ofReal (s^q) ≤
      ENNReal.ofReal ((coordinateSquareMass y)^(q/2))*ENNReal.ofReal ((matrixSquareMass G)^q)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hMass _)]
    exact ENNReal.ofReal_le_ofReal hReal
  calc
    _ ≤ ∫⁻ y, F y*H A ∂ν := lintegral_mono hPoint
    _ = (∫⁻ y, F y ∂ν)*H A := lintegral_mul_const _ hF
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (lintegral_coordinateSquareMass_rpow_le σ (by positivity) (by linarith)) zero_le

end NHBandPoisson
