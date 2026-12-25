module

public import NHBandPoisson.GaussianClippedFourthPowerEnvelope
public import NHBandPoisson.RectangularGaussianMatrixLaw

/-! Absolute row and column bounds give dimension-uniform estimates for
clipped fourth powers of a Gaussian matrix image. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem sum_abs_matrix_col_le_of_sum_abs_mulVec_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {K : ℝ} (hA : ∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ j, |x j|) (j : J) :
    (∑ i, |A i j|) ≤ K := by
  have h := hA (Pi.single j 1)
  simp only [Matrix.mulVec_single_one, Pi.single_apply, apply_ite abs, abs_one, abs_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at h
  exact h

theorem exists_gaussianMatrixImage_exp_sum_clippedFourthPower_le {K : ℝ} (hK : 0 < K) :
    ∃ D ≥ (0 : ℝ), ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ),
      (∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|) →
      (∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|) →
      ∀ {T b : ℝ}, 0 ≤ T → 0 ≤ b → 4 * b * T ^ 3 * K ≤ 1 →
      let μ := (stdGaussian (EuclideanSpace ℝ I)).map (rectangularEuclideanLinear A)
      let f (x : EuclideanSpace ℝ I) := Real.exp (b * ∑ i, (min |x i| T) ^ 4)
      Integrable f μ ∧ (∫ x, f x ∂μ) ≤ Real.exp (D * b * (Fintype.card I : ℝ)) := by
  obtain ⟨D, hD, hScalar⟩ := exists_integral_exp_clippedFourthPowerEnvelope_le K hK.le
  refine ⟨D, hD, ?_⟩
  intro I _ _ A hCol hRow T b hT hb hSmall μ f
  let X := I → ℝ
  let E := EuclideanSpace ℝ I
  let e : X ≃ᵐ E := MeasurableEquiv.toLp 2 X
  let L := rectangularEuclideanLinear A
  let ν := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let F := L ∘ e
  have hF : Measurable F := L.continuous.measurable.comp e.measurable
  have hμ : μ = ν.map F := by
    unfold μ F
    rw [← Measure.map_map L.continuous.measurable e.measurable, show ν.map e = stdGaussian E from map_pi_eq_stdGaussian]
  let g (r : ℝ) := Real.exp (b * clippedFourthPowerEnvelope T (K * r))
  let G (x : X) := ∏ i, g (x i)
  have hf : Measurable f := by unfold f; fun_prop
  have hS := hScalar hT hb hSmall
  have hGI : Integrable G ν := Integrable.fintype_prod (f := fun _ ↦ g) fun _ ↦ hS.1
  have hMajor (x : X) : f (F x) ≤ G x := by
    change Real.exp (b * ∑ i, (min |(A *ᵥ x) i| T) ^ 4) ≤ _
    unfold G g
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hb
    have hR : ∀ i, ∑ j, |A i j| ≤ K := fun i ↦
      sum_abs_matrix_col_le_of_sum_abs_mulVec_le Aᵀ hRow i
    have hC : ∀ j, ∑ i, |A i j| ≤ K := sum_abs_matrix_col_le_of_sum_abs_mulVec_le A hCol
    simpa only [div_self hK.ne', one_mul] using sum_clippedFourthPower_mulVec_le A hK hT hR hC x
  have hFI : Integrable (f ∘ F) ν := hGI.mono' (hf.comp hF).aestronglyMeasurable (ae_of_all _ fun x ↦ by
    change ‖f (F x)‖ ≤ G x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hMajor x)
  refine ⟨by rw [hμ]; exact (integrable_map_measure hf.aestronglyMeasurable hF.aemeasurable).mpr hFI, ?_⟩
  rw [hμ, integral_map hF.aemeasurable hf.aestronglyMeasurable]
  refine (integral_mono hFI hGI hMajor).trans ?_
  change (∫ x : X, ∏ i, g (x i) ∂ν) ≤ _
  rw [integral_fintype_prod_eq_pow g]
  have hG : 0 ≤ ∫ x, g x ∂gaussianReal 0 1 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hG' : (∫ x, g x ∂gaussianReal 0 1) ≤ Real.exp (D * b) :=
    hS.2.trans ((add_comm _ _).le.trans (Real.add_one_le_exp (D * b)))
  exact (pow_le_pow_left₀ hG hG' _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)

end NHBandPoisson
