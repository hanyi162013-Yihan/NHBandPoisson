module

public import NHBandPoisson.CircularRatio
public import NHBandPoisson.MeanSpectralDensity
public import NHBandPoisson.CircularGaussian

/-! Circularity of the Gaussian boxes and of their expected eigenvalue measures. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal Polynomial ENNReal BigOperators

namespace NHBandPoisson

theorem circularGaussian_map_mul_unit (σ : ℝ≥0) (c : ℂ) (hc : ‖c‖₊ = 1) :
    (circularGaussian σ).map (fun w ↦ w * c) = circularGaussian σ := by
  let ν := Measure.pi (fun _ : Unit ↦ circularGaussian σ)
  have hν : ν.map (fun x ↦ x ()) = circularGaussian σ :=
    (measurePreserving_eval (μ := fun _ : Unit ↦ circularGaussian σ) ()).map_eq
  have hM : Measurable (fun w : ℂ ↦ w * c) := (continuous_id.mul continuous_const).measurable
  calc
    _ = (ν.map (fun x ↦ x ())).map (fun w ↦ w * c) := by rw [hν]
    _ = ν.map (fun x ↦ x () * c) := Measure.map_map hM (measurable_pi_apply ())
    _ = _ := by
      simpa [ν, hc, mul_comm] using (circularGaussian_weighted_sum (fun _ : Unit ↦ σ) (fun _ ↦ c))

theorem circularGaussian_map_rotateComplex (σ : ℝ≥0) (θ : ℝ) :
    (circularGaussian σ).map (rotateComplex θ) = circularGaussian σ :=
  circularGaussian_map_mul_unit σ _ (Complex.nnnorm_exp_ofReal_mul_I θ)

theorem matrixLaw_map_smul_unit (W ℓ : ℕ) (c : ℂ) (hc : ‖c‖₊ = 1) :
    (matrixLaw W ℓ).map (fun A ↦ c • A) = matrixLaw W ℓ := by
  let f (x : DirectedEntry W ℓ → ℂ) (j : DirectedEntry W ℓ) := x j * c
  have hf : Measurable f := Measurable.of_eval fun _ ↦ (measurable_pi_apply _).mul_const _
  have hs : Measurable (fun A : BandMatrix W ℓ ↦ c • A) := ((continuous_const (y := c) : Continuous (fun _ : BandMatrix W ℓ ↦ c)).smul continuous_id).measurable
  have he : (fun A : BandMatrix W ℓ ↦ c • A) ∘ assemble = assemble ∘ f := by
    funext x i j
    by_cases h : Adjacent i.1 j.1
    · simp [assemble, h, f, mul_comm]
    · simp [assemble, h]
  unfold matrixLaw
  rw [Measure.map_map hs (continuous_assemble W ℓ).measurable, he,
    ← Measure.map_map (continuous_assemble W ℓ).measurable hf]
  congr 1
  unfold sampleLaw
  rw [Measure.pi_map_pi (f := fun _ ↦ fun w : ℂ ↦ w * c) (fun _ ↦
    ((continuous_id.mul continuous_const).measurable :
      Measurable (fun w : ℂ ↦ w * c)).aemeasurable)]
  simp only [entryLaw_eq_circularGaussian, circularGaussian_map_mul_unit _ _ hc]

theorem openMatrixLaw_map_smul_unit (W ℓ : ℕ) (c : ℂ) (hc : ‖c‖₊ = 1) :
    (openMatrixLaw W ℓ).map (fun A ↦ c • A) = openMatrixLaw W ℓ := by
  have hm : Measurable (fun A : BandMatrix W ℓ ↦ c • A) := ((continuous_const (y := c) : Continuous (fun _ : BandMatrix W ℓ ↦ c)).smul continuous_id).measurable
  have hC := (continuous_cutPeriodicWrap W ℓ).measurable
  have hE : (fun A : BandMatrix W ℓ ↦ c • A) ∘ cutPeriodicWrap =
      cutPeriodicWrap ∘ (fun A : BandMatrix W ℓ ↦ c • A) := by
    funext A i j
    by_cases h : OpenAdjacent i.1 j.1 <;> simp [cutPeriodicWrap, h]
  rw [← matrixLaw_map_cutPeriodicWrap, Measure.map_map hm hC, hE, ← Measure.map_map hC hm,
    matrixLaw_map_smul_unit W ℓ c hc]

theorem charpoly_smul_of_ne_zero {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    (c • A).charpoly =
      Polynomial.C (c ^ Fintype.card I) * A.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    Matrix.eval_charpoly]
  have hM : Matrix.scalar I z - c • A = c • (Matrix.scalar I (c⁻¹ * z) - A) := by
    rw [smul_sub]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h, ← mul_assoc, mul_inv_cancel₀ hc]
  rw [hM, Matrix.det_smul]

theorem roots_charpoly_smul_of_ne_zero {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    (c • A).charpoly.roots = A.charpoly.roots.map (fun w ↦ w * c) := by
  rw [charpoly_smul_of_ne_zero A hc, Polynomial.roots_C_mul _ (pow_ne_zero _ hc)]
  have h : (Polynomial.C c⁻¹ * Polynomial.X : ℂ[X]) =
      Polynomial.C c⁻¹ * Polynomial.X + Polynomial.C 0 := by simp
  rw [h, Polynomial.roots_comp_C_mul_X_add_C _ _ _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))]
  simp [Ring.inverse_eq_inv, mul_comm]

/-- A rotation-invariant Gaussian box has a circular expected spectrum. -/
theorem expectedSpectrum_map_rotateComplex_of_matrixLaw
    {W ℓ : ℕ} (μ : Measure (BandMatrix W ℓ)) (θ : ℝ)
    (hμ : μ.map (fun A ↦ Complex.exp ((θ : ℂ) * Complex.I) • A) = μ) :
    (expectedSpectrum μ).map (rotateComplex θ) = expectedSpectrum μ := by
  let c := Complex.exp ((θ : ℂ) * Complex.I)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hM : Measurable (fun A : BandMatrix W ℓ ↦ c • A) := ((continuous_const (y := c) : Continuous (fun _ : BandMatrix W ℓ ↦ c)).smul continuous_id).measurable
  have hRot := (continuous_rotateComplex θ).measurable
  ext S hS
  let F : ℂ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  let G (A : BandMatrix W ℓ) := ∑ j, F (orderedEigenvalues A j)
  have hF : Measurable F := measurable_const.indicator hS
  have hG : Measurable G := Finset.measurable_fun_sum _ fun j _ ↦
    hF.comp (measurable_orderedEigenvalues.eval (a := j))
  have hF' : Measurable (fun z ↦ F (rotateComplex θ z)) := hF.comp hRot
  rw [← one_mul (((expectedSpectrum μ).map (rotateComplex θ)) S),
    ← lintegral_indicator_const hS, lintegral_map hF hRot, lintegral_expectedSpectrum μ hF',
    ← one_mul (expectedSpectrum μ S), ← lintegral_indicator_const hS, lintegral_expectedSpectrum μ hF]
  have he (A : BandMatrix W ℓ) :
      (∑ j, F (rotateComplex θ (orderedEigenvalues A j))) = G (c • A) := by
    unfold G
    rw [sum_orderedEigenvalues_eq_sum_roots (c • A) F, roots_charpoly_smul_of_ne_zero A hc,
      Multiset.map_map]
    exact sum_orderedEigenvalues_eq_sum_roots A (F ∘ rotateComplex θ)
  simp_rw [he]
  change (∫⁻ A, G (c • A) ∂μ) = _
  rw [← lintegral_map hG hM, hμ]

theorem expectedSpectrum_matrixLaw_map_rotateComplex (W ℓ : ℕ) (θ : ℝ) :
    (expectedSpectrum (matrixLaw W ℓ)).map (rotateComplex θ) = expectedSpectrum (matrixLaw W ℓ) :=
  expectedSpectrum_map_rotateComplex_of_matrixLaw _ _ (matrixLaw_map_smul_unit W ℓ _
    (Complex.nnnorm_exp_ofReal_mul_I θ))

theorem expectedSpectrum_openMatrixLaw_map_rotateComplex (W ℓ : ℕ) (θ : ℝ) :
    (expectedSpectrum (openMatrixLaw W ℓ)).map (rotateComplex θ) = expectedSpectrum (openMatrixLaw W ℓ) :=
  expectedSpectrum_map_rotateComplex_of_matrixLaw _ _ (openMatrixLaw_map_smul_unit W ℓ _
    (Complex.nnnorm_exp_ofReal_mul_I θ))

end NHBandPoisson
