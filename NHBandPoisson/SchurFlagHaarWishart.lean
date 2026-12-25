module

public import NHBandPoisson.SchurFlagDividedContinuity
public import NHBandPoisson.SchurFlagRingFrameAction
public import NHBandPoisson.ComplexWishartDensity
public import NHBandPoisson.DependentRowProduct

/-! The reciprocal covariance moment written with independent block Wishart matrices. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
local notation "B" => Matrix (Fin k) (Fin k) ℂ

private theorem flagConstraintCovariance_mul_right {I J : Type*} [Fintype I] [Fintype J]
    (D : Matrix I I ℂ) (X : Matrix I J ℂ) (T : Matrix J J ℂ) :
    flagConstraintCovariance D (X*T) = Tᴴ * flagConstraintCovariance D X * T := by
  simp only [flagConstraintCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem schurFlagRingBlockCovariance_mul_right
    (d : R ≃ Site W L) (X : V) (T : B) (i : Fin L) :
    schurFlagRingBlockCovariance d (X*T) i =
      Tᴴ * schurFlagRingBlockCovariance d X i * T := by
  unfold schurFlagRingBlockCovariance schurFlagRingRawBlockCovariance
  rw [flagConstraintCovariance_mul_right,Matrix.mul_smul,Matrix.smul_mul]

theorem det_re_conjTranspose_mul_right {I : Type*} [Fintype I] [DecidableEq I]
    (T A : Matrix I I ℂ) : (Tᴴ*A*T).det.re = ‖T.det‖^2*A.det.re := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
  change (conj T.det * A.det * T.det).re = _
  rw [mul_right_comm, mul_comm (conj T.det),Complex.mul_conj,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_eq_norm_sq]

def schurFlagGaussianCovarianceReciprocal (d : R ≃ Site W L) (X : V) : ℝ≥0∞ :=
  ENNReal.ofReal ((Xᴴ*X).det.re^(W*L) /
    ∏ i : Fin L, (schurFlagRingBlockCovariance d X i).det.re^W)

theorem measurable_schurFlagGaussianCovarianceReciprocal (d : R ≃ Site W L) :
    Measurable (schurFlagGaussianCovarianceReciprocal d) := by
  have hC (i : Fin L) : Continuous (fun X : V ↦ schurFlagRingBlockCovariance d X i) := by
    unfold schurFlagRingBlockCovariance schurFlagRingRawBlockCovariance flagConstraintCovariance
    exact (continuous_const (y := (1/3:ℂ))).smul
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  have hD : Measurable (fun X : V ↦ ∏ i : Fin L, (schurFlagRingBlockCovariance d X i).det.re^W) :=
    Finset.measurable_fun_prod _ (fun i _ ↦
      ((Complex.continuous_re.comp (hC i).matrix_det).pow W).measurable)
  have hN : Measurable (fun X : V ↦ (Xᴴ*X).det.re^(W*L)) :=
    ((Complex.continuous_re.comp (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_det).pow
      (W*L)).measurable
  exact (hN.div hD).ennreal_ofReal

theorem schurFlagGaussianCovarianceReciprocal_mul_right
    (d : R ≃ Site W L) (X : V) (T : B) (hT : T.det ≠ 0) :
    schurFlagGaussianCovarianceReciprocal d (X*T) = schurFlagGaussianCovarianceReciprocal d X := by
  unfold schurFlagGaussianCovarianceReciprocal
  congr 1
  have hGram : (X*T)ᴴ*(X*T) = Tᴴ*(Xᴴ*X)*T := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hGram,det_re_conjTranspose_mul_right]
  simp_rw [schurFlagRingBlockCovariance_mul_right,det_re_conjTranspose_mul_right,mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← pow_mul (‖T.det‖^2)]
  let c := ‖T.det‖^2
  change (c^(W*L)*(Xᴴ*X).det.re^(W*L))/(c^(W*L)*_) = _
  exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hT)))

theorem lintegral_schurFlagHaarCovarianceReciprocal_eq_gaussian (d : R ≃ Site W L) :
    (∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂complexUnitaryHaar R) =
      ∫⁻ X, schurFlagGaussianCovarianceReciprocal d X ∂circularGaussianRowArrayLaw R (Fin k) (1/2) := by
  rw [lintegral_gaussianColumns_eq_haarFlag (by norm_num : (1/2:ℝ≥0) ≠ 0) _
    (measurable_schurFlagGaussianCovarianceReciprocal d)
    (fun X T _ hT ↦ schurFlagGaussianCovarianceReciprocal_mul_right d X T hT)]
  apply lintegral_congr
  intro u
  unfold schurFlagGaussianCovarianceReciprocal schurFlagHaarCovarianceReciprocal
  rw [schurFlagUnitaryColumns_gram,Matrix.det_one,Complex.one_re,one_pow,one_div]

def schurFlagWishartCovarianceReciprocal (W : ℕ) (A : Fin L → B) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ i, A i).det.re^(W*L) /
    ∏ i : Fin L, (frameMassThreePointAverage (finRotate L) A i).det.re^W)

theorem schurFlagGaussianCovarianceReciprocal_eq_wishart (hL : 3 ≤ L)
    (d : R ≃ Site W L) (X : V) :
    schurFlagGaussianCovarianceReciprocal d X =
      schurFlagWishartCovarianceReciprocal W (fun i ↦ schurFlagRingBlockMass d X i) := by
  unfold schurFlagGaussianCovarianceReciprocal schurFlagWishartCovarianceReciprocal
  simp_rw [sum_schurFlagRingBlockMass d X,schurFlagRingBlockCovariance_eq_threePointAverage hL]

theorem measurable_schurFlagWishartCovarianceReciprocal (W L k : ℕ) :
    Measurable (schurFlagWishartCovarianceReciprocal (L := L) (k := k) W) := by
  have hEval (i : Fin L) : Measurable (fun A : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ A i) := measurable_pi_apply i
  have hDet : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det.re) :=
    (Complex.continuous_re.comp (continuous_id.matrix_det :
      Continuous (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det))).measurable
  have hE (i : Fin L) (a b : Fin k) : Measurable (fun A : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ A i a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hEval i))
  have hSum : Measurable (fun A : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ ∑ i, A i) := by
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_pi_iff.mpr
    intro b
    change Measurable (fun A : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ (∑ i, A i) a b)
    have hEq (A : Fin L → Matrix (Fin k) (Fin k) ℂ) :
        (∑ i, A i) a b = ∑ i, A i a b := Matrix.sum_apply a b _ _
    simp_rw [hEq]
    exact Finset.measurable_fun_sum _ (fun i _ ↦ hE i a b)
  have hA (i : Fin L) : Measurable (fun A : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ frameMassThreePointAverage (finRotate L) A i) := by
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_pi_iff.mpr
    intro b
    change Measurable (fun A : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ (1/3:ℂ) *
      (A ((finRotate L).symm i) a b + A i a b + A (finRotate L i) a b))
    exact (((hE ((finRotate L).symm i) a b).add (hE i a b)).add (hE (finRotate L i) a b)).const_mul (1/3:ℂ)
  have hProd : Measurable (fun A : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ ∏ i, (frameMassThreePointAverage (finRotate L) A i).det.re^W) :=
    Finset.measurable_fun_prod _ (fun i _ ↦ (hDet.comp (hA i)).pow_const W)
  exact (((hDet.comp hSum).pow_const (W*L)).div hProd).ennreal_ofReal

theorem schurFlagRingBlockMass_eq_gram (d : R ≃ Site W L) (X : V) (i : Fin L) :
    schurFlagRingBlockMass d X i =
      complexWishartColumnGram (X.submatrix (schurFlagRingBlockEmbedding d i) id)ᵀ := by
  unfold complexWishartColumnGram schurFlagRingBlockMass flagConstraintCovariance
  rw [Matrix.transpose_transpose]
  have h := flagActiveRows_mul (schurFlagRingBlockEmbedding d i) X
  rw [← h,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem measurePreserving_schurFlagGaussianBlockMasses (d : R ≃ Site W L) :
    MeasurePreserving (fun X : V ↦ fun i ↦ schurFlagRingBlockMass d X i)
      (circularGaussianRowArrayLaw R (Fin k) (1/2)) (Measure.pi (fun _ : Fin L ↦ complexWishartLaw W k)) := by
  let σ : ℝ≥0 := 1/2
  let μ := Measure.pi (fun _ : Fin k ↦ circularGaussian σ)
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site W L ↦ Fin k → ℂ) d
  let C := MeasurableEquiv.curry (Fin L) (Fin W) (Fin k → ℂ)
  let F (Y : Matrix (Fin W) (Fin k) ℂ) := complexWishartColumnGram Yᵀ
  have hE : MeasurePreserving E (circularGaussianRowArrayLaw R (Fin k) σ)
      (Measure.pi (fun _ : Site W L ↦ μ)) := measurePreserving_piCongrLeft (fun _ : Site W L ↦ μ) d
  have hC : MeasurePreserving C (Measure.pi (fun _ : Site W L ↦ μ))
      (Measure.pi (fun _ : Fin L ↦ circularGaussianRowArrayLaw (Fin W) (Fin k) σ)) :=
    measurePreserving_curry_const μ
  have hG : MeasurePreserving (complexWishartColumnGram (I := Fin W) (J := Fin k))
      (circularGaussianRowArrayLaw (Fin k) (Fin W) σ) (complexWishartLaw W k) :=
    ⟨continuous_complexWishartColumnGram.measurable,rfl⟩
  have hF : MeasurePreserving F (circularGaussianRowArrayLaw (Fin W) (Fin k) σ) (complexWishartLaw W k) :=
    hG.comp (measurePreserving_transpose_circularGaussianRowArray σ)
  have hPi := measurePreserving_pi
    (fun _ : Fin L ↦ circularGaussianRowArrayLaw (Fin W) (Fin k) σ)
    (fun _ : Fin L ↦ complexWishartLaw W k) (fun _ ↦ hF)
  have hT := (hPi.comp hC).comp hE
  have hEq : (fun X : V ↦ fun i ↦ schurFlagRingBlockMass d X i) =
      (fun Y i ↦ F (Y i)) ∘ C ∘ E := by
    funext X i
    rw [schurFlagRingBlockMass_eq_gram]
    have hX : X.submatrix (schurFlagRingBlockEmbedding d i) id = C (E X) i := by
      ext a b
      change X (d.symm (i,a)) b = E X (i,a) b
      have h := MeasurableEquiv.piCongrLeft_apply_apply d
        (β := fun _ : Site W L ↦ Fin k → ℂ) X (d.symm (i,a))
      rw [d.apply_symm_apply] at h
      exact congrFun h.symm b
    rw [hX]
    rfl
  rw [hEq]
  exact hT

theorem lintegral_schurFlagHaarCovarianceReciprocal_eq_wishart (hL : 3 ≤ L)
    (d : R ≃ Site W L) :
    (∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂complexUnitaryHaar R) =
      ∫⁻ A, schurFlagWishartCovarianceReciprocal W A ∂Measure.pi (fun _ : Fin L ↦ complexWishartLaw W k) := by
  rw [lintegral_schurFlagHaarCovarianceReciprocal_eq_gaussian d]
  simp_rw [schurFlagGaussianCovarianceReciprocal_eq_wishart hL d]
  exact (measurePreserving_schurFlagGaussianBlockMasses d).lintegral_comp
    (measurable_schurFlagWishartCovarianceReciprocal W L k)

end NHBandPoisson
