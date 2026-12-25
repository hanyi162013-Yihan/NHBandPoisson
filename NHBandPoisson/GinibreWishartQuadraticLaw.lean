module

public import NHBandPoisson.GinibreWishartPolarLaw
public import NHBandPoisson.GaussianBlockMassLaw
public import NHBandPoisson.GinibreGammaConcentration

/-! Every unit quadratic form of a scaled rectangular Wishart matrix has the same scalar gamma law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

def ginibreWishartQuadraticValue (v : F → ℂ) (R : M) : ℝ :=
  (star v ⬝ᵥ (R *ᵥ v)).re

theorem continuous_ginibreWishartQuadraticValue (v : F → ℂ) :
    Continuous (ginibreWishartQuadraticValue v) := by
  unfold ginibreWishartQuadraticValue dotProduct
  exact Complex.continuous_re.comp (continuous_finsetSum _ (fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp
      (continuous_id.matrix_mulVec continuous_const))))

private theorem ginibreWishartQuadraticValue_smul (v : F → ℂ) (c : ℝ) (R : M) :
    ginibreWishartQuadraticValue v (c • R) = c*ginibreWishartQuadraticValue v R := by
  unfold ginibreWishartQuadraticValue
  rw [Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re]
  rfl

private def ginibreGaussianProjection {r : ℕ} (v : F → ℂ) (G : Matrix F (Fin r) ℂ) : Fin r → ℂ :=
  fun j ↦ ∑ i, conj (v i)*G i j

private theorem ginibreWishartQuadraticValue_gram {r : ℕ} (v : F → ℂ) (G : Matrix F (Fin r) ℂ) :
    ginibreWishartQuadraticValue v (complexRowGram G) =
      directionLengthSq (ginibreGaussianProjection v G) := by
  unfold ginibreWishartQuadraticValue complexRowGram
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  have hStar : star (Gᴴ *ᵥ v) = star v ᵥ* G := by
    simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.star_mulVec Gᴴ v
  rw [← hStar]
  have h (j : Fin r) : star ((Gᴴ *ᵥ v) j) = ginibreGaussianProjection v G j := by
    simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,map_sum,map_mul,
      ginibreGaussianProjection,Complex.star_def,Complex.conj_conj,mul_comm]
  rw [dotProduct,Complex.re_sum]
  unfold directionLengthSq
  apply Finset.sum_congr rfl
  intro j _
  rw [← h]
  change (conj ((Gᴴ *ᵥ v) j) * (Gᴴ *ᵥ v) j).re = ‖conj ((Gᴴ *ᵥ v) j)‖^2
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.norm_conj]

private theorem measurePreserving_ginibreGaussianProjection {r : ℕ}
    (v : F → ℂ) (hv : directionLengthSq v = 1) :
    MeasurePreserving (ginibreGaussianProjection (r := r) v)
      (circularGaussianRowArrayLaw F (Fin r) (1/2))
      (Measure.pi (fun _ : Fin r ↦ circularGaussian (1/2))) := by
  let S (x : F → ℂ) := ∑ i, conj (v i)*x i
  have hσ : (∑ i : F, (1/2 : ℝ≥0) * ‖conj (v i)‖₊^2) = 1/2 := by
    apply NNReal.eq
    simp only [NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm,Complex.norm_conj,
      NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,← Finset.mul_sum]
    change (1/2 : ℝ)*directionLengthSq v = _
    rw [hv,mul_one]
  have hS : MeasurePreserving S (Measure.pi (fun _ : F ↦ circularGaussian (1/2))) (circularGaussian (1/2)) :=
    ⟨(continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_apply i))).measurable, by
      simpa only [S,hσ] using circularGaussian_weighted_sum (fun _ : F ↦ (1/2 : ℝ≥0)) (fun i ↦ conj (v i))⟩
  exact (measurePreserving_pi _ _ (fun _ : Fin r ↦ hS)).comp
    (measurePreserving_transpose_circularGaussianRowArray (I := F) (J := Fin r) (1/2))

set_option maxHeartbeats 2000000 in
/-- A width-scaled unit quadratic form is gamma with shape equal to the number of columns. -/
theorem map_ginibreScaledWishartLaw_quadratic (r : ℕ) (w : ℝ) (hw : 0 < w)
    (v : F → ℂ) (hv : directionLengthSq v = 1) :
    (ginibreScaledWishartLaw w (r+1) k).map (fun R ↦ w*ginibreWishartQuadraticValue v R) =
      gammaMeasure (r+1) 1 := by
  let S (R : M) := (w⁻¹ : ℝ) • R
  let f (R : M) := w*ginibreWishartQuadraticValue v R
  have hS : Measurable S := (continuous_id.const_smul (w⁻¹ : ℝ)).measurable
  have hf : Measurable f := ((continuous_ginibreWishartQuadraticValue v).const_mul w).measurable
  have hScale : f ∘ S = ginibreWishartQuadraticValue v := by
    funext R
    simp only [f,S,Function.comp_apply,ginibreWishartQuadraticValue_smul,← mul_assoc,
      mul_inv_cancel₀ hw.ne',one_mul]
  have hStandard : complexWishartLaw (r+1) k =
      (circularGaussianRowArrayLaw F (Fin (r+1)) (1/2)).map complexRowGram := by
    have h1 : ginibreScaledWishartLaw 1 (r+1) k = complexWishartLaw (r+1) k := by
      unfold ginibreScaledWishartLaw
      rw [inv_one,show (fun R : M ↦ (1:ℝ) • R) = id from funext (one_smul ℝ),Measure.map_id]
    simpa only [NNReal.coe_one,h1,mul_one,one_div] using
      ginibreScaledWishartLaw_eq_rowGram (1:ℝ≥0) zero_lt_one (r+1) k
  unfold ginibreScaledWishartLaw
  change ((complexWishartLaw (r+1) k).map S).map f = _
  rw [Measure.map_map hf hS,hScale,hStandard,
    Measure.map_map (continuous_ginibreWishartQuadraticValue v).measurable continuous_complexRowGram.measurable]
  have hProj := measurePreserving_ginibreGaussianProjection (r := r+1) v hv
  have hEq : ginibreWishartQuadraticValue v ∘ complexRowGram =
      directionLengthSq ∘ ginibreGaussianProjection (r := r+1) v :=
    funext (ginibreWishartQuadraticValue_gram v)
  rw [hEq,← Measure.map_map continuous_directionLengthSq.measurable hProj.measurable,hProj.map_eq,
    standardGaussianBlockMass_map]

end NHBandPoisson
