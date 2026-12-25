module

public import NHBandPoisson.GinibreFlatCompactIntegral
public import NHBandPoisson.GinibreFlatGaussianModeLaw

/-! Evaluation of the flat Gaussian weight over all nonconstant site modes. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate NNReal

namespace NHBandPoisson

variable {l k : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "V" => Fin l × (F × F)
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (F × F) J ℂ

def ginibreFlatGaussianEval (n : ℕ) (x : A) : ℂ :=
  ginibreFlatPolarProduct (((l+1:ℕ):ℂ))⁻¹ n
    (ginibreFlatSiteMatrix x) (fun i ↦ (ginibreFlatSiteMatrix x i)ᴴ)

theorem continuous_ginibreFlatGaussianEval (n : ℕ) :
    Continuous (ginibreFlatGaussianEval (l:=l) (k:=k) n) := by
  have hCont (i : J) : Continuous (fun x : A ↦ ginibreFlatSiteMatrix x i) :=
    continuous_matrix fun j q ↦ (continuous_apply i).comp (continuous_apply (j,q))
  have hSum : Continuous (fun x : A ↦ ∑ i : J, (ginibreFlatSiteMatrix x i)ᴴ) :=
    continuous_finsetSum _ (fun i _ ↦ (hCont i).matrix_conjTranspose)
  unfold ginibreFlatGaussianEval ginibreFlatPolarProduct
  exact ((hSum.const_smul ((((l+1:ℕ):ℂ))⁻¹)).matrix_det.pow _).mul
    (continuous_finsetProd _ fun i _ ↦ (hCont i).matrix_det.pow _)

private theorem ginibreFlatModeAverage (x : M) (z : V → ℂ) :
    (((l+1:ℕ):ℂ))⁻¹ •
      ∑ i : J, (ginibreFlatSiteMatrix (ginibreFlatFourierRotate l (ginibreAssembleSiteModes x z)) i)ᴴ =
        (((((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ) • x)ᴴ) := by
  ext i j
  have hh := congrArg (starRingEnd ℂ)
    (ginibreFlatFourierRotate_average l (ginibreAssembleSiteModes x z) (j,i))
  simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,
    ginibreFlatSiteMatrix,Matrix.of_apply,smul_eq_mul]
  simp only [map_mul,map_inv₀,map_natCast,map_sum] at hh
  simpa only [ginibreAssembleSiteModes,Matrix.of_apply,Fin.cases_zero,starRingEnd_apply,star_mul'] using hh

private theorem ginibreFlatGramScale (n : ℕ) (x : M) :
    let c : ℝ := (Real.sqrt ((l+1:ℕ):ℝ))⁻¹
    (((c:ℂ) • x)ᴴ).det^(n*(l+1))*((c:ℂ) • x).det^(n*(l+1)) =
      ((((l+1:ℕ):ℂ))⁻¹)^(k*n*(l+1))*((xᴴ).det*x.det)^(n*(l+1)) := by
  let c : ℝ := (Real.sqrt ((l+1:ℕ):ℝ))⁻¹
  have hc : (c:ℂ)*(c:ℂ)=(((l+1:ℕ):ℂ))⁻¹ := by
    rw [← pow_two]
    unfold c
    rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]
  change (((c:ℂ) • x)ᴴ).det^(n*(l+1))*((c:ℂ) • x).det^(n*(l+1))=_
  rw [← mul_pow,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]
  simp only [Matrix.det_smul,Fintype.card_fin]
  have h : ((c:ℂ)^k*(xᴴ).det)*((c:ℂ)^k*x.det) =
      ((c:ℂ)*(c:ℂ))^k*((xᴴ).det*x.det) := by
    rw [mul_pow]
    ring
  rw [h,hc,mul_pow,← pow_mul,Nat.mul_assoc]

theorem integral_ginibreFlatGaussianModeEvaluation (n : ℕ) (x : M) (σ : ℝ≥0) :
    (∫ z : V → ℂ,
      ginibreFlatGaussianEval n (ginibreFlatFourierRotate l (ginibreAssembleSiteModes x z))
      ∂Measure.pi (fun _ ↦ circularGaussian σ)) =
      ((((l+1:ℕ):ℂ))⁻¹)^(k*n*(l+1))*((xᴴ).det*x.det)^(n*(l+1)) := by
  simp only [ginibreFlatGaussianEval,ginibreFlatPolarProduct,ginibreFlatModeAverage]
  rw [integral_const_mul,integral_ginibreFlatGaussianConditional]
  exact ginibreFlatGramScale (l:=l) n x

end NHBandPoisson
