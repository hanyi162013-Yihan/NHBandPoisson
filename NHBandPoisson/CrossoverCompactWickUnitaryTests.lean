module

public import NHBandPoisson.CrossoverCompactWickUnitaryProduct
public import NHBandPoisson.CrossoverUnitaryCoefficientDensity
public import NHBandPoisson.CompactCharacteristicCovarianceTests

/-! Fixed independent Gaussian blocks asymptotically decouple the
cubic phase from every continuous test of the unitary endpoint. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k d : ℕ}
local notation "I" => Fin d×(Fin k×Fin k)
local notation "G" => ComplexUnitary (Fin k)

set_option maxHeartbeats 12500000 in
theorem tendsto_integral_crossoverCompactWickUnitaryProducts_tests_sub_zero
    [Nonempty (Fin k)] {K : Type*} (B : Finset K) (u : K→Fin 3→I) (c : K→ℝ)
    (N : ℕ→ℕ) (t α : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (hα₀ : Tendsto α atTop (𝓝 0))
    (T P : ℝ) (hT : ∀ᶠ n in atTop,(N n:ℝ)*t n≤T) (hP : ∀ᶠ n in atTop,(N n:ℝ)*(α n)^2≤P)
    (g : C(G,ℂ)) :
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let μN n := Measure.pi (fun _ : Fin (N n) ↦ μ)
    let w := crossoverWickBlockPolynomial B u c
    let m n (x : Fin (N n)→I→ℝ) := α n*∑ i,w (x i)
    let V n (x : Fin (N n)→I→ℝ) := ginibreOrderedFinProduct
      (fun i ↦ crossoverGaussianUnitaryBlock (t n) (x i))
    let s n (x : Fin (N n)→I→ℝ) := Complex.exp (Complex.I*(m n x:ℂ))
    Tendsto (fun n ↦
      (∫ x,s n x*g (V n x) ∂μN n)-(∫ x,s n x ∂μN n)*(∫ x,g (V n x) ∂μN n))
      atTop (𝓝 0) := by
  intro μ μN w m V s
  have hC (n : ℕ) : Continuous (V n) :=
    (continuous_ginibreOrderedFinProduct (N n)).comp (continuous_pi fun i ↦
      (continuous_crossoverGaussianUnitaryBlock (t n)).comp (continuous_apply i))
  have hS (n : ℕ) (x : Fin (N n)→I→ℝ) : ‖s n x‖≤1 :=
    (Complex.norm_exp_I_mul_ofReal _).le
  have hW : Measurable w := measurable_crossoverWickBlockPolynomial B u c
  have hM (n : ℕ) : Measurable (m n) :=
    (Finset.measurable_fun_sum _ fun i _ ↦ hW.comp (measurable_pi_apply i)).const_mul _
  have hs (n : ℕ) : Measurable (s n) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hM n)))
  let F n := compactCharacteristicCovarianceCLM (μN n) (hC n).measurable (hs n) (hS n)
  have hF (n : ℕ) : ‖F n‖≤2 :=
    norm_compactCharacteristicCovarianceCLM_le (μN n) (hC n).measurable (hs n) (hS n)
  change Tendsto (fun n ↦ F n g) atTop (𝓝 0)
  refine tendsto_continuousLinearMap_apply_zero_of_dense_span
    (dense_crossoverUnitaryCoefficientTests_span k) F 2 hF ?_ g
  intro f hf
  obtain ⟨J,hJ,hJdec,hJne,ρ,i,j,hρ,hf⟩ := exists_crossoverUnitaryCoefficient_of_mem hf
  let Z n (x : Fin (N n)→I→ℝ) := (ρ (V n x)).val
  let E : Matrix J J ℂ →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hZ (n : ℕ) : Integrable (Z n) (μN n) := by
    have hz : Continuous (Z n) := continuous_subtype_val.comp (hρ.1.comp (hC n))
    refine (integrable_const (1:ℝ)).mono' hz.aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ (CStarRing.norm_coe_unitary (ρ (V n x))).le
  have hsZ (n : ℕ) : Integrable (fun x ↦ s n x • Z n x) (μN n) :=
    (hZ n).bdd_smul 1 (hs n).aestronglyMeasurable (ae_of_all _ (hS n))
  have h := tendsto_norm_integral_crossoverCompactWickUnitaryRepresentationProducts_sub_zero
    ρ hρ B u c N t α ht ht₀ hα₀ T P hT hP
  have hZlim : Tendsto (fun n ↦ (∫ x,s n x • Z n x ∂μN n)-
      (∫ x,s n x ∂μN n) • (∫ x,Z n x ∂μN n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h
  have hE := (E.continuous.tendsto 0).comp hZlim
  rw [map_zero] at hE
  refine hE.congr fun n ↦ ?_
  change E ((∫ x,s n x • Z n x ∂μN n)-
      (∫ x,s n x ∂μN n) • (∫ x,Z n x ∂μN n)) = F n f
  have he (x : Fin (N n)→I→ℝ) : E (Z n x)=f (V n x) := (hf (V n x)).symm
  rw [map_sub,map_smul,← E.integral_comp_comm (hsZ n),← E.integral_comp_comm (hZ n)]
  simp only [map_smul,he,smul_eq_mul]
  rfl

end NHBandPoisson
