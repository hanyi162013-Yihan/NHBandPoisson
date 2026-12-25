module

public import NHBandPoisson.CrossoverBulkScalarAnchorCovariance
public import NHBandPoisson.CrossoverBulkNormalizedScalarMeasurable
public import NHBandPoisson.GaussianRowFrameHaarLaw
public import NHBandPoisson.GaussianRowArrayTranspose
public import NHBandPoisson.PeriodicCenteredEigenlineLaw
public import Mathlib.MeasureTheory.Measure.Prod

/-! The homogeneous Wishart field and its scalar trace tilt are
unchanged by a common unitary conjugation of the radial matrices. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped NNReal ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "J" => Fin (l+1)

theorem map_complexWishartLaw_crossoverBulkConjugateRadial (r : ℕ) (v : U) :
    (complexWishartLaw r k).map (crossoverBulkConjugateRadial v)=complexWishartLaw r k := by
  let μ := circularGaussianRowArrayLaw (Fin r) (Fin k) (1/2)
  let G (z : Matrix (Fin r) (Fin k) ℂ) := zᴴ*z
  let T (z : Matrix (Fin r) (Fin k) ℂ) := z*(v⁻¹).val
  have hG : Measurable G := (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).measurable
  have hG₀ : complexWishartLaw r k=μ.map G := by
    have ht : MeasurePreserving (Matrix.transpose : Matrix (Fin k) (Fin r) ℂ→Matrix (Fin r) (Fin k) ℂ)
        (circularGaussianRowArrayLaw (Fin k) (Fin r) (1/2)) μ :=
      measurePreserving_transpose_circularGaussianRowArray (1/2)
    unfold complexWishartLaw
    rw [← ht.map_eq,Measure.map_map hG ht.measurable]
    rfl
  have hT : MeasurePreserving T μ μ := measurePreserving_circularGaussianRowArray_mul_unitary (1/2) v⁻¹
  have hEq : crossoverBulkConjugateRadial v ∘ G=G ∘ T := by
    funext z
    change v.val*(zᴴ*z)*v.valᴴ=(z*v.valᴴ)ᴴ*(z*v.valᴴ)
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hG₀,Measure.map_map (continuous_crossoverBulkConjugateRadial v).measurable hG,hEq,
    ← Measure.map_map hG hT.measurable,hT.map_eq]

theorem map_ginibreScaledWishartLaw_crossoverBulkConjugateRadial (W : ℝ) (r : ℕ) (v : U) :
    (ginibreScaledWishartLaw W r k).map (crossoverBulkConjugateRadial v)=ginibreScaledWishartLaw W r k := by
  let f (S : M) := (W⁻¹:ℝ) • S
  have hf : Measurable f := by
    change Measurable ((W⁻¹:ℝ) • (id:M→M))
    exact (continuous_id.const_smul _).measurable
  have hv := (continuous_crossoverBulkConjugateRadial v).measurable
  have hEq : crossoverBulkConjugateRadial v ∘ f=f ∘ crossoverBulkConjugateRadial v := by
    funext R
    simp only [Function.comp_apply,f,crossoverBulkConjugateRadial,Matrix.mul_smul,Matrix.smul_mul]
  unfold ginibreScaledWishartLaw
  change ((complexWishartLaw r k).map f).map (crossoverBulkConjugateRadial v)=(complexWishartLaw r k).map f
  rw [Measure.map_map hv hf,hEq,← Measure.map_map hf hv,map_complexWishartLaw_crossoverBulkConjugateRadial]

theorem measurePreserving_crossoverBulkConjugateWishartField
    (W : ℝ) (r : ℕ) (v : U) :
    MeasurePreserving (fun S : J→M ↦ crossoverBulkConjugateRadial v ∘ S)
      (Measure.pi fun _ : J ↦ ginibreScaledWishartLaw W r k)
      (Measure.pi fun _ : J ↦ ginibreScaledWishartLaw W r k) := by
  let : IsProbabilityMeasure (ginibreScaledWishartLaw W r k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_id.const_smul (W⁻¹:ℝ) : Continuous ((W⁻¹:ℝ) • (id:M→M))).measurable.aemeasurable).mpr inferInstance
  exact measurePreserving_pi _ _ fun _ ↦
    ⟨(continuous_crossoverBulkConjugateRadial v).measurable,map_ginibreScaledWishartLaw_crossoverBulkConjugateRadial W r v⟩

theorem measurePreserving_crossoverBulkConjugateWishartField_tilted
    (W : ℝ) (r : ℕ) (v : ComplexUnitary (Fin (k+1))) (a : ℂ) :
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W r (k+1))
    let g (S : J→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :=
      ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace a S).re)
    MeasurePreserving (fun S ↦ crossoverBulkConjugateRadial v ∘ S)
      (μ.withDensity g) (μ.withDensity g) := by
  intro μ g
  let T (S : J→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) := crossoverBulkConjugateRadial v ∘ S
  have hT : MeasurePreserving T μ μ := measurePreserving_crossoverBulkConjugateWishartField W r v
  have hg : Measurable g := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l) a)).exp).ennreal_ofReal
  have hCov : g ∘ T=g := by
    funext S
    change ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace a (T S)).re)=_
    rw [crossoverBulkShiftedScalarFirstTrace_conj]
  refine ⟨hT.measurable,?_⟩
  simpa only [hCov] using map_withDensity_comp_of_measurePreserving hT hg

end NHBandPoisson
