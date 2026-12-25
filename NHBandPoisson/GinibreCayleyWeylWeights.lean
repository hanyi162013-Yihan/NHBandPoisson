module

public import NHBandPoisson.GinibreHermitianWeylVolume
public import NHBandPoisson.GinibreCayleyVolumeRecurrence
public import NHBandPoisson.GinibreUnitaryWeylLaw

/-! The Hermitian Weyl volume and scalar Cayley transformations yield
the circular Vandermonde and independent scalar Cauchy factors. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Unitary Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => HermitianMatrixCoordinates k

def ginibreCayleyHermitianChart (x : X) : U :=
  ginibreCayley (hermitianMatrixOfCoordinates x) (isHermitian_hermitianMatrixOfCoordinates x)

theorem ginibreCayleyCoordinateUnitary_eq_hermitianChart (x : F × F → ℝ) :
    ginibreCayleyCoordinateUnitary x =
      ginibreCayleyHermitianChart (ginibreHermitianRealVolumeEquiv k x) := by
  apply Subtype.ext
  have he : ginibreHermitianCoordinateMap k x =
      hermitianMatrixOfCoordinates (ginibreHermitianRealVolumeEquiv k x) :=
    (ginibreHermitianCoordinateMap_apply x).trans (ginibreHermitianRealCoordinates_eq_realVolumeEquiv k x)
  exact congrArg (fun H : M ↦ ginibreCayleyNumerator H*(ginibreCayleyDenominator H)⁻¹) he

theorem measurable_ginibreCayleyHermitianChart : Measurable (ginibreCayleyHermitianChart (k:=k)) := by
  have h := measurable_ginibreCayleyCoordinateUnitary.comp (ginibreHermitianRealVolumeEquiv k).symm.measurable
  simp only [Function.comp_def,ginibreCayleyCoordinateUnitary_eq_hermitianChart,
    MeasurableEquiv.apply_symm_apply] at h
  exact h

theorem lintegral_ginibreCayleyHermitianChart (f : U → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : X, ginibreHermitianCayleyWeight x*f (ginibreCayleyHermitianChart x)) =
      ginibreCayleyUnitaryMeasure k univ*(∫⁻ u : U, f u ∂complexUnitaryHaar F) := by
  have hM : Measurable (fun x : X ↦ ginibreHermitianCayleyWeight x*f (ginibreCayleyHermitianChart x)) :=
    (measurable_ginibreHermitianCayleyWeight k).mul (hf.comp measurable_ginibreCayleyHermitianChart)
  rw [← (volume_preserving_ginibreHermitianRealVolumeEquiv k).lintegral_comp hM]
  have he (x : F × F → ℝ) :
      ginibreHermitianCayleyWeight (ginibreHermitianRealVolumeEquiv k x) =
        ginibreCayleyCoordinateDensity x := by
    unfold ginibreHermitianCayleyWeight ginibreCayleyCoordinateDensity ginibreCayleyDensity
    rw [ginibreHermitianCoordinateMap_apply,ginibreHermitianRealCoordinates_eq_realVolumeEquiv,
      Real.rpow_neg (by positivity),Real.rpow_natCast,pow_mul]
  simp only [he,← ginibreCayleyCoordinateUnitary_eq_hermitianChart]
  have h : (∫⁻ x, ginibreCayleyCoordinateDensity x*f (ginibreCayleyCoordinateUnitary x)) =
      ∫⁻ x, f (ginibreCayleyCoordinateUnitary x) ∂ginibreCayleyCoordinateMeasure k := by
    unfold ginibreCayleyCoordinateMeasure
    exact (lintegral_withDensity_eq_lintegral_mul volume (g := fun x ↦ f (ginibreCayleyCoordinateUnitary x))
      measurable_ginibreCayleyCoordinateDensity (hf.comp measurable_ginibreCayleyCoordinateUnitary)).symm
  rw [h,← lintegral_map hf measurable_ginibreCayleyCoordinateUnitary]
  change (∫⁻ u, f u ∂ginibreCayleyUnitaryMeasure k)=_
  rw [ginibreCayleyUnitaryMeasure_eq_haar,lintegral_smul_measure,smul_eq_mul]
  simp [Measure.smul_apply,smul_eq_mul]

private theorem det_ginibreCayleyDenominator_orbital (x : F → ℝ) (u : U) :
    (ginibreCayleyDenominator (ginibreHermitianOrbitalMatrix x u)).det =
      ∏ i, (1-Complex.I*(x i:ℂ)) := by
  let D := Matrix.diagonal (fun i ↦ (x i:ℂ))
  let φ := conjStarAlgAut ℂ M u
  have he : ginibreCayleyDenominator (ginibreHermitianOrbitalMatrix x u) =
      φ (ginibreCayleyDenominator D) := by
    change ginibreCayleyDenominator (φ D)=φ (ginibreCayleyDenominator D)
    simp only [ginibreCayleyDenominator,map_sub,map_smul,map_one]
  have hc (A : M) : (φ A).det=A.det := by
    change (u.val*A*u.valᴴ).det = _
    rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,
      complexUnitary_mul_conjTranspose,Matrix.det_one,one_mul]
  rw [he,hc,ginibreCayleyDenominator]
  unfold D
  rw [← Matrix.diagonal_smul (R:=ℂ),← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.det_diagonal]
  rfl

theorem ginibreHermitianCayleyWeight_orbital (x : F → ℝ) (u : U) :
    ginibreHermitianCayleyWeight (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u)) =
      ENNReal.ofReal ((∏ i, (1+(x i)^2)^k)⁻¹) := by
  unfold ginibreHermitianCayleyWeight
  rw [hermitianMatrixOfCoordinates_readout _ (isHermitian_ginibreHermitianOrbitalMatrix x u),
    det_ginibreCayleyDenominator_orbital,norm_prod,← Finset.prod_pow]
  simp_rw [ginibreScalarCayley_norm_denominator_sq]
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← Finset.prod_pow]

theorem ginibreCayleyHermitianChart_orbital (x : F → ℝ) (u : U) :
    ginibreCayleyHermitianChart (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u)) =
      ginibreUnitaryAngleOrbit (ginibreScalarCayleyAngle ∘ x) u := by
  let D : M := Matrix.diagonal (fun i ↦ (x i:ℂ))
  have hd : D.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr
    (fun i ↦ by change star (x i:ℂ)=(x i:ℂ); simp)
  let φ := conjStarAlgAut ℂ M u
  have hφ : (φ D).IsHermitian := isHermitian_ginibreHermitianOrbitalMatrix x u
  apply Subtype.ext
  have hRep : hermitianMatrixOfCoordinates (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u)) = φ D :=
    hermitianMatrixOfCoordinates_readout _ (isHermitian_ginibreHermitianOrbitalMatrix x u)
  calc
    _ = (ginibreCayley (φ D) hφ).val := congrArg
      (fun A : M ↦ ginibreCayleyNumerator A*(ginibreCayleyDenominator A)⁻¹) hRep
    _ = φ (ginibreCayley D hd).val := ginibreCayley_starAlgAut_val u D hd hφ
    _ = _ := by
      have hD := ginibreCayley_diagonal_val x hd
      rw [hD]
      change _ = u.val*Matrix.diagonal (fun i ↦ (AddCircle.toCircle (ginibreScalarCayleyAngle (x i)):ℂ))*u.valᴴ
      simp only [toCircle_ginibreScalarCayleyAngle,φ,conjStarAlgAut_apply]
      rfl

def ginibreCayleyWeylFactor (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((4:ℝ)^Fintype.card (FlagLowerEntry k))⁻¹)

theorem ginibreCayleyWeylFactor_ne_zero (k : ℕ) : ginibreCayleyWeylFactor k≠0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

theorem ginibreCayleyWeylFactor_ne_top (k : ℕ) : ginibreCayleyWeylFactor k≠⊤ := ENNReal.ofReal_ne_top

theorem ginibreCayleyWeylWeight_factorization (x : F → ℝ) (u : U) :
    ENNReal.ofReal (ginibreWeylGaussianWeight x) *
      ginibreHermitianCayleyWeight (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u)) =
    ginibreCayleyWeylFactor k*ENNReal.ofReal (ginibreCircularWeylWeight (ginibreScalarCayleyAngle ∘ x))*
      (∏ i, ginibreScalarCayleyWeight (x i)) := by
  rw [ginibreHermitianCayleyWeight_orbital]
  unfold ginibreCayleyWeylFactor ginibreCircularWeylWeight ginibreScalarCayleyWeight
  simp only [Function.comp_apply,toCircle_ginibreScalarCayleyAngle]
  have hv := norm_sq_det_ginibreCayleyVandermonde x
  change ‖(Matrix.vandermonde (fun i ↦ ginibreScalarCayley (x i))).det‖^2 = _ at hv
  rw [hv,← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),Finset.prod_inv_distrib]
  have hK : (∏ i, (1+(x i)^2)^k) = (∏ i, (1+(x i)^2)^(k-1))*(∏ i, (1+(x i)^2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hk : k - 1 + 1 = k := by have := i.isLt; omega
    rw [← pow_succ,hk]
  rw [hK]
  let P : ℝ := ∏ i : F, (1+(x i)^2)
  let Q : ℝ := ∏ i, (1+(x i)^2)^(k-1)
  let C : ℝ := 4^Fintype.card (FlagLowerEntry k)
  let W := ginibreWeylGaussianWeight x
  change ENNReal.ofReal W*ENNReal.ofReal ((Q*P)⁻¹) =
    ENNReal.ofReal (C⁻¹)*ENNReal.ofReal (C*W/Q)*ENNReal.ofReal (P⁻¹)
  have hP : 0<P := Finset.prod_pos fun _ _ ↦ by positivity
  have hQ : 0<Q := Finset.prod_pos fun _ _ ↦ by positivity
  have hC : 0<C := by unfold C; positivity
  have hW : 0≤W := ginibreWeylGaussianWeight_nonneg x
  calc
    _ = ENNReal.ofReal (W*(Q*P)⁻¹) := (ENNReal.ofReal_mul hW).symm
    _ = ENNReal.ofReal ((C⁻¹*(C*W/Q))*P⁻¹) := by
      congr 1
      field_simp [hP.ne',hQ.ne',hC.ne']
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C⁻¹*(C*W/Q)),
        ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)]

end NHBandPoisson
