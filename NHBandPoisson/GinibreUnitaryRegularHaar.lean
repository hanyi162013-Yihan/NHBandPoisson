module

public import NHBandPoisson.GinibreUnitaryRegularSpectrum
public import NHBandPoisson.GinibreHermitianRegularSpectrum
public import NHBandPoisson.GinibreCayleyHaarMeasure

/-! In the Cayley chart the scalar Cayley map preserves multiplicities.
Haar probability therefore gives full mass to simple spectra. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Unitary Set
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

def ginibreScalarCayley (a : ℝ) : ℂ :=
  (1+Complex.I*(a:ℂ))/(1-Complex.I*(a:ℂ))

private theorem ginibreScalarCayley_denominator_ne_zero (a : ℝ) :
    1-Complex.I*(a:ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp [Complex.mul_re] at h'

theorem ginibreScalarCayley_injective : Function.Injective ginibreScalarCayley := by
  intro a b h
  unfold ginibreScalarCayley at h
  have h' := (div_eq_div_iff (ginibreScalarCayley_denominator_ne_zero a)
    (ginibreScalarCayley_denominator_ne_zero b)).mp h
  have h'' : (2*Complex.I)*((a:ℂ)-(b:ℂ))=0 := by linear_combination h'
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h'').resolve_left
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)))

theorem ginibreCayley_starAlgAut_val (Q : U) (H : M) (hH : H.IsHermitian)
    (hQH : (conjStarAlgAut ℂ M Q H).IsHermitian) :
    (ginibreCayley (conjStarAlgAut ℂ M Q H) hQH).val =
      conjStarAlgAut ℂ M Q (ginibreCayley H hH).val := by
  let φ := conjStarAlgAut ℂ M Q
  change ginibreCayleyNumerator (φ H)*(ginibreCayleyDenominator (φ H))⁻¹ =
    φ (ginibreCayleyNumerator H*(ginibreCayleyDenominator H)⁻¹)
  have hN : ginibreCayleyNumerator (φ H) = φ (ginibreCayleyNumerator H) := by
    simp only [ginibreCayleyNumerator,map_add,map_one,map_smul]
  have hD : ginibreCayleyDenominator (φ H) = φ (ginibreCayleyDenominator H) := by
    simp only [ginibreCayleyDenominator,map_sub,map_one,map_smul]
  rw [hN,hD,map_mul,Matrix.nonsing_inv_eq_ringInverse,Matrix.nonsing_inv_eq_ringInverse]
  congr 1
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_ginibreCayleyDenominator H hH)).map_ringInverse φ |>.symm

theorem ginibreCayley_diagonal_val (d : Fin k → ℝ)
    (hd : (Matrix.diagonal (fun i ↦ (d i:ℂ))).IsHermitian) :
    (ginibreCayley (Matrix.diagonal (fun i ↦ (d i:ℂ))) hd).val =
      Matrix.diagonal (fun i ↦ ginibreScalarCayley (d i)) := by
  change ginibreCayleyNumerator (Matrix.diagonal (fun i ↦ (d i:ℂ))) *
      (ginibreCayleyDenominator (Matrix.diagonal (fun i ↦ (d i:ℂ))))⁻¹ = _
  let q (i : Fin k) := 1-Complex.I*(d i:ℂ)
  have hI : (Matrix.diagonal q)⁻¹=Matrix.diagonal (fun i ↦ (q i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ginibreScalarCayley_denominator_ne_zero (d i))
  rw [ginibreCayleyNumerator,ginibreCayleyDenominator,← Matrix.diagonal_smul (R:=ℂ),← Matrix.diagonal_one,
    Matrix.diagonal_add,Matrix.diagonal_sub]
  change Matrix.diagonal (fun i ↦ 1+Complex.I*(d i:ℂ))*(Matrix.diagonal q)⁻¹ = _
  rw [hI,Matrix.diagonal_mul_diagonal]
  congr 1

private theorem ginibreCharpoly_unitary_conjugation (Q : U) (H : M) :
    (conjStarAlgAut ℂ M Q H).charpoly = H.charpoly := by
  change (Q.val*H*Q.valᴴ).charpoly=_
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]

theorem ginibreCayley_charpoly_separable {H : M} (hH : H.IsHermitian)
    (hSimple : H.charpoly.Separable) : (ginibreCayley H hH).val.charpoly.Separable := by
  let Q := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let D : M := Matrix.diagonal (fun i ↦ (d i:ℂ))
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr (by
    intro i
    change star (d i:ℂ)=(d i:ℂ)
    simp)
  have hSpectral : H=conjStarAlgAut ℂ M Q D := hH.spectral_theorem
  have hS : D.charpoly.Separable := by
    rwa [hSpectral,ginibreCharpoly_unitary_conjugation] at hSimple
  have hInjective : Function.Injective (fun i ↦ (d i:ℂ)) := by
    dsimp only [D] at hS
    rwa [Matrix.charpoly_diagonal,Polynomial.separable_prod_X_sub_C_iff] at hS
  have hCayley : (ginibreCayley H hH).val =
      conjStarAlgAut ℂ M Q (Matrix.diagonal (fun i ↦ ginibreScalarCayley (d i))) := by
    have hQ : (conjStarAlgAut ℂ M Q D).IsHermitian := hSpectral ▸ hH
    rw [← ginibreCayley_diagonal_val d hD,← ginibreCayley_starAlgAut_val Q D hD hQ]
    congr 2
  rw [hCayley,ginibreCharpoly_unitary_conjugation,Matrix.charpoly_diagonal,
    Polynomial.separable_prod_X_sub_C_iff]
  intro i j h
  exact hInjective (congrArg Complex.ofReal (ginibreScalarCayley_injective h))

theorem ae_complexUnitaryHaar_charpoly_separable (k : ℕ) :
    ∀ᵐ u ∂complexUnitaryHaar (Fin k), u.val.charpoly.Separable := by
  have hC : ∀ᵐ u ∂ginibreCayleyUnitaryMeasure k, u.val.charpoly.Separable := by
    unfold ginibreCayleyUnitaryMeasure
    rw [(measurableEmbedding_ginibreCayleyCoordinateUnitary (k:=k)).ae_map_iff]
    filter_upwards
      [(ae_ginibreHermitianCoordinateMap_charpoly_separable k).filter_mono
        (withDensity_absolutelyContinuous _ _).ae_le] with x hx
    unfold ginibreCayleyCoordinateUnitary
    exact ginibreCayley_charpoly_separable _ hx
  rwa [ginibreCayleyUnitaryMeasure_eq_haar,Measure.ae_ennreal_smul_measure_iff
    (ginibreCayleyUnitaryMeasure_univ_ne_zero k)] at hC

end NHBandPoisson
