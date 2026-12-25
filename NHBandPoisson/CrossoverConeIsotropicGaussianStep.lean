module

public import NHBandPoisson.CrossoverConeFactorProductIteration
public import NHBandPoisson.CrossoverCompactGaussianConjugation

/-! A positive Gaussian step with unitary symmetry and the first-order
matrix fluctuations of the free cone diffusion. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => CrossoverPositiveCone k

def crossoverConeIsotropicGaussianStep {k : ℕ} (t : ℝ) (H : M[k]) : M[k] :=
  let Z := (1 : M[k]) + ((Real.sqrt t / 2 : ℝ) : ℂ) • H
  Z*Zᴴ + ((((k : ℝ)*t/4) : ℝ) : ℂ) • (1 : M[k])

theorem continuous_crossoverConeIsotropicGaussianStep (k : ℕ) (t : ℝ) :
    Continuous (crossoverConeIsotropicGaussianStep (k := k) t) := by
  let Z (H : M[k]) := (1 : M[k]) + ((Real.sqrt t / 2 : ℝ) : ℂ) • H
  have hLin : Continuous (fun H : M[k] ↦ ((Real.sqrt t / 2 : ℝ) : ℂ) • H) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun H : M[k] ↦ ((Real.sqrt t / 2 : ℝ) : ℂ) * H i j)
    exact (continuous_id.matrix_elem i j).const_mul _
  have hZ : Continuous Z := (continuous_const (y := (1 : M[k]))).add hLin
  exact (hZ.matrix_mul hZ.matrix_conjTranspose).add continuous_const

theorem posDef_crossoverConeIsotropicGaussianStep (k : ℕ) (H : M[k+1]) {t : ℝ} (ht : 0 < t) :
    (crossoverConeIsotropicGaussianStep t H).PosDef := by
  let Z := (1 : M[k+1]) + ((Real.sqrt t / 2 : ℝ) : ℂ) • H
  let z : ℝ := ((k+1 : ℕ):ℝ)*t/4
  have hz : 0 < z := div_pos (mul_pos (by positivity) ht) (by norm_num)
  change (Z*Zᴴ + (z:ℂ) • (1 : M[k+1])).PosDef
  refine Matrix.PosDef.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Z) ?_
  rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.posDef_diagonal_iff]
  intro i
  change 0 < (z:ℂ)*1
  rw [mul_one]
  exact Complex.pos_iff.mpr ⟨hz,rfl⟩

theorem crossoverConeIsotropicGaussianStep_congruence {k : ℕ} (t : ℝ) (u : U[k]) (H : M[k]) :
    crossoverConeFactorCongruence u.val (crossoverConeIsotropicGaussianStep t H) =
      crossoverConeIsotropicGaussianStep t (crossoverConeFactorCongruence u.val H) := by
  let A := Unitary.conjStarAlgAut ℂ M[k] u
  change A (crossoverConeIsotropicGaussianStep t H) = crossoverConeIsotropicGaussianStep t (A H)
  unfold crossoverConeIsotropicGaussianStep
  simp only [← Matrix.star_eq_conjTranspose,map_add,map_mul,map_star,map_one,map_smul]

theorem crossoverConeIsotropicGaussianStep_eq_quadratic {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (H : M[k]) (hH : H.IsHermitian) :
    crossoverConeIsotropicGaussianStep t H =
      1 + (Real.sqrt t : ℂ) • H + ((t/4:ℝ) : ℂ) • (H*H) +
        ((((k : ℝ)*t/4) : ℝ) : ℂ) • (1 : M[k]) := by
  let s : ℂ := (Real.sqrt t / 2 : ℝ)
  have hStar : star s = s := Complex.conj_ofReal _
  have hSum : s+s = (Real.sqrt t : ℂ) := by unfold s; push_cast; ring
  have hSq : s*s = ((t/4:ℝ) : ℂ) := by
    have h : (Real.sqrt t / 2)^2 = t/4 := by rw [div_pow,Real.sq_sqrt ht]; norm_num
    unfold s
    rw [← Complex.ofReal_mul,← sq,h]
  unfold crossoverConeIsotropicGaussianStep
  change (1+s • H)*(1+s • H)ᴴ + _ = _
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,hStar,hH.eq,
    ← hSum,← hSq]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,smul_smul,add_smul]
  abel

theorem isProbabilityMeasure_crossoverCompactHermitianGaussian (k : ℕ) :
    IsProbabilityMeasure (crossoverCompactHermitianGaussian k 1) := by
  unfold crossoverCompactHermitianGaussian
  exact (Measure.isProbabilityMeasure_map_iff
    (crossoverCompactFrobeniusCoordinates k).continuous.measurable.aemeasurable).mpr inferInstance

def crossoverConeIsotropicGaussianStepLaw (k : ℕ) (t : ℝ) : ProbabilityMeasure M[k] :=
  ProbabilityMeasure.map
    ⟨crossoverCompactHermitianGaussian k 1,isProbabilityMeasure_crossoverCompactHermitianGaussian k⟩
    (crossoverConeIsotropicGaussianStep t)

theorem map_crossoverConeIsotropicGaussianStepLaw_unitary (k : ℕ) (t : ℝ) (u : U[k]) :
    (crossoverConeIsotropicGaussianStepLaw k t : Measure M[k]).map (crossoverConeFactorCongruence u.val) =
      crossoverConeIsotropicGaussianStepLaw k t := by
  let μ := crossoverCompactHermitianGaussian k 1
  let Q := crossoverConeIsotropicGaussianStep (k := k) t
  let A := crossoverConeFactorCongruence u.val
  have hQ : Measurable Q := (continuous_crossoverConeIsotropicGaussianStep k t).measurable
  have hA : Measurable A := measurable_crossoverConeFactorCongruence u.val
  have hEq : (A : M[k] → M[k]) ∘ Q = Q ∘ A := funext fun H ↦ crossoverConeIsotropicGaussianStep_congruence t u H
  have hμ : μ.map A = μ := map_crossoverCompactHermitianGaussian_unitary 1 u
  change (μ.map Q).map A = μ.map Q
  rw [Measure.map_map hA hQ,hEq,← Measure.map_map hQ hA,hμ]

def crossoverConeIsotropicGaussianFactor (k : ℕ) {t : ℝ} (ht : 0 < t) (H : M[k+1]) : M[k+1] :=
  crossoverPositiveConeCholeskyFactor k
    ⟨crossoverConeIsotropicGaussianStep t H,posDef_crossoverConeIsotropicGaussianStep k H ht⟩

theorem measurable_crossoverConeIsotropicGaussianFactor (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Measurable (crossoverConeIsotropicGaussianFactor k ht) := by
  have hC : Measurable (crossoverPositiveConeCholeskyFactor k) :=
    (continuous_crossoverCholeskyStateFromEndpoints k).snd.measurable.comp
      (crossoverPositiveConeCholeskyChart k).symm.measurable
  exact hC.comp ((continuous_crossoverConeIsotropicGaussianStep (k+1) t).measurable.subtype_mk)

def crossoverConeIsotropicGaussianFactorLaw (k : ℕ) {t : ℝ} (ht : 0 < t) : ProbabilityMeasure M[k+1] :=
  ProbabilityMeasure.map
    ⟨crossoverCompactHermitianGaussian (k+1) 1,isProbabilityMeasure_crossoverCompactHermitianGaussian (k+1)⟩
    (crossoverConeIsotropicGaussianFactor k ht)

theorem map_crossoverConeIsotropicGaussianFactorLaw_gram (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (crossoverConeIsotropicGaussianFactorLaw k ht : Measure M[k+1]).map crossoverConeGramReadout =
      crossoverConeIsotropicGaussianStepLaw (k+1) t := by
  let μ := crossoverCompactHermitianGaussian (k+1) 1
  let A := crossoverConeIsotropicGaussianFactor k ht
  change (μ.map A).map crossoverConeGramReadout = μ.map (crossoverConeIsotropicGaussianStep t)
  rw [Measure.map_map (measurable_crossoverConeGramReadout (k+1)) (measurable_crossoverConeIsotropicGaussianFactor k ht)]
  congr 1
  funext H
  exact crossoverPositiveConeCholeskyFactor_gram k
    ⟨crossoverConeIsotropicGaussianStep t H,posDef_crossoverConeIsotropicGaussianStep k H ht⟩

theorem ae_crossoverConeIsotropicGaussianFactorLaw_isUnit (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ A ∂(crossoverConeIsotropicGaussianFactorLaw k ht : Measure M[k+1]), IsUnit A := by
  have hS : MeasurableSet {A : M[k+1] | IsUnit A} := by
    have h : {A : M[k+1] | IsUnit A} = {A | A.det ≠ 0} := by
      ext A
      exact (Matrix.isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero
    rw [h]
    exact (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl
  change ∀ᵐ A ∂(crossoverCompactHermitianGaussian (k+1) 1).map
    (crossoverConeIsotropicGaussianFactor k ht), IsUnit A
  rw [ae_map_iff (measurable_crossoverConeIsotropicGaussianFactor k ht).aemeasurable hS]
  exact ae_of_all _ fun H ↦ by
    let Q : P[k+1] := ⟨crossoverConeIsotropicGaussianStep t H,posDef_crossoverConeIsotropicGaussianStep k H ht⟩
    change IsUnit (crossoverPositiveConeCholeskyFactor k Q)
    exact isUnit_of_mul_isUnit_left ((crossoverPositiveConeCholeskyFactor_gram k Q).symm ▸ Q.property.isUnit)

theorem map_crossoverConeIsotropicGaussianFactorProductLaw_gram_unitary (k : ℕ) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (u : U[k+1]) :
    ((crossoverConeFactorProductLaw (crossoverConeIsotropicGaussianFactorLaw k ht) n : Measure M[k+1]).map
      crossoverConeGramReadout).map (crossoverConeFactorCongruence u.val) =
      (crossoverConeFactorProductLaw (crossoverConeIsotropicGaussianFactorLaw k ht) n : Measure M[k+1]).map
        crossoverConeGramReadout := by
  apply map_crossoverConeFactorProductLaw_gram_unitary k _ (ae_crossoverConeIsotropicGaussianFactorLaw_isUnit k ht) _ n u
  intro u
  rw [map_crossoverConeIsotropicGaussianFactorLaw_gram,map_crossoverConeIsotropicGaussianStepLaw_unitary]

end NHBandPoisson
