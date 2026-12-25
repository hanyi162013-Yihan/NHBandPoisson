module

public import NHBandPoisson.CrossoverConeAmbientVolume
public import NHBandPoisson.CrossoverSpectralLogVolume
public import NHBandPoisson.GinibreFrameTangentNormalization

/-! Weyl integration in logarithmic eigenvalues for the normalized cone volume. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Unitary
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

private theorem ginibreHermitianOrbitalMatrix_posDef_iff {k : ℕ}
    (y : Fin k→ℝ) (u : ComplexUnitary (Fin k)) :
    (ginibreHermitianOrbitalMatrix y u).PosDef ↔ ∀ i,0<y i := by
  unfold ginibreHermitianOrbitalMatrix
  rw [Unitary.conjStarAlgAut_apply]
  have hu : IsUnit u.val := Unitary.isUnit_coe
  rw [hu.posDef_star_right_conjugate_iff,Matrix.posDef_diagonal_iff]
  simp [Complex.pos_iff]

private theorem det_re_ginibreHermitianOrbitalMatrix {k : ℕ}
    (y : Fin k→ℝ) (u : ComplexUnitary (Fin k)) :
    (ginibreHermitianOrbitalMatrix y u).det.re=∏ i,y i := by
  unfold ginibreHermitianOrbitalMatrix
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,det_unitary_congruence,
    Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

theorem lintegral_crossoverConeInvariantVolume_weyl_scaled (k : ℕ)
    (f : Matrix (Fin (k+1)) (Fin (k+1)) ℂ→ℝ≥0∞) (hf : Measurable f) :
    ginibreStandardGaussianFactor^((k+1)*(k+1))*(∫⁻ P,f P ∂crossoverConeInvariantVolume k)=
      (ENNReal.ofReal (ginibreWeylGaussianMass (k+1)))⁻¹*ginibreStandardGaussianFactor^(k+1)*
        (∫⁻ x : Fin (k+1)→ℝ, ENNReal.ofReal (crossoverConeWeylDenominator x^2)*
          ∫⁻ u : ComplexUnitary (Fin (k+1)), f (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u)
            ∂complexUnitaryHaar (Fin (k+1))) := by
  classical
  let r := k+1
  let X := HermitianMatrixCoordinates r
  let H := hermitianMatrixOfCoordinates (n:=r)
  let μ := complexUnitaryHaar (Fin r)
  let S : Set (Fin r→ℝ) := {y | ∀ i,0<y i}
  let B (y : Fin r→ℝ) := ∫⁻ u : ComplexUnitary (Fin r),f (ginibreHermitianOrbitalMatrix y u) ∂μ
  let Q (y : Fin r→ℝ) := ENNReal.ofReal (ginibreWeylGaussianWeight y * ((∏ i,y i)^r)⁻¹)*B y
  let g (x : X) := hermitianConeWeight x*f (H x)
  have hH : Measurable H := (continuous_hermitianMatrixOfCoordinates r).measurable
  have hg : Measurable g := (measurable_hermitianConeWeight r).mul (hf.comp hH)
  have hS : MeasurableSet S := by
    have hEq : S=⋂ i : Fin r,(fun y : Fin r→ℝ ↦ y i) ⁻¹' Set.Ioi 0 := by ext y; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_Ioi
  have hOrb (y : Fin r→ℝ) (u : ComplexUnitary (Fin r)) :
      g (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix y u))=
        if y∈S then ENNReal.ofReal (((∏ i,y i)^r)⁻¹)*f (ginibreHermitianOrbitalMatrix y u) else 0 := by
    unfold g hermitianConeWeight
    change (if (hermitianMatrixOfCoordinates (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix y u))).PosDef then _ else _) *
      f (hermitianMatrixOfCoordinates (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix y u)))=_
    rw [hermitianMatrixOfCoordinates_readout _ (isHermitian_ginibreHermitianOrbitalMatrix y u),
      ginibreHermitianOrbitalMatrix_posDef_iff,det_re_ginibreHermitianOrbitalMatrix]
    by_cases hy : y∈S <;> simp [S] at hy ⊢
  have hInte (y : Fin r→ℝ) : ENNReal.ofReal (ginibreWeylGaussianWeight y)*
      (∫⁻ u : ComplexUnitary (Fin r), g (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix y u)) ∂μ)=
      S.indicator Q y := by
    simp_rw [hOrb]
    by_cases hy : y∈S
    · simp only [hy,ite_true,Set.indicator_of_mem]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
        ← ENNReal.ofReal_mul (ginibreWeylGaussianWeight_nonneg y)]
    · simp [hy]
  have hWeyl := lintegral_ginibreHermitianWeylVolume g hg
  let A (y : Fin r→ℝ) := ENNReal.ofReal (ginibreWeylGaussianWeight y)*
    (∫⁻ u : ComplexUnitary (Fin r), g (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix y u)) ∂μ)
  have hA : A=S.indicator Q := funext hInte
  change _=(ENNReal.ofReal (ginibreWeylGaussianMass r))⁻¹*ginibreStandardGaussianFactor^r*
    (∫⁻ y,A y) at hWeyl
  rw [hA,lintegral_indicator hS,lintegral_crossoverSpectralExp r Q,card_ginibreHermitianComponent] at hWeyl
  have hForm (x : Fin r→ℝ) : ENNReal.ofReal (Real.exp (∑ i,x i))*Q (fun i ↦ Real.exp (x i))=
      ENNReal.ofReal (crossoverConeWeylDenominator x^2)*B (fun i ↦ Real.exp (x i)) := by
    unfold Q
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 2
    rw [mul_comm (ginibreWeylGaussianWeight _),← mul_assoc,crossoverSpectralExp_weylVolumeWeight]
  simp_rw [hForm] at hWeyl
  rw [crossoverConeInvariantVolume_eq_hermitianConeMeasure,lintegral_smul_measure,smul_eq_mul,
    lintegral_map hf hH]
  change ginibreStandardGaussianFactor^(r*r)*((2:ℝ≥0∞)^ginibreTriangularDimension r*
    (∫⁻ x,(f ∘ H) x ∂hermitianConeMeasure r))=_
  rw [hermitianConeMeasure,lintegral_withDensity_eq_lintegral_mul _ (measurable_hermitianConeWeight r) (hf.comp hH),
    ← mul_assoc,← card_ginibreFlagLowerEntry]
  exact hWeyl

theorem lintegral_crossoverConeInvariantVolume_weyl (k : ℕ)
    (f : Matrix (Fin (k+1)) (Fin (k+1)) ℂ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ P,f P ∂crossoverConeInvariantVolume k)=
      ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1))*
        (∫⁻ x : Fin (k+1)→ℝ, ENNReal.ofReal (crossoverConeWeylDenominator x^2)*
          ∫⁻ u : ComplexUnitary (Fin (k+1)), f (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u)
            ∂complexUnitaryHaar (Fin (k+1))) := by
  let r := k+1
  let b := crossoverConePositiveRootCount r
  let c := ginibreStandardGaussianFactor
  let p := ENNReal.ofReal (2*Real.pi)
  let d := ENNReal.ofReal (ginibreWeylGaussianMass r)
  have hDim : 2*b+r=r*r := by
    rw [show b=ginibreTriangularDimension r from crossoverConePositiveRootCount_eq_triangularDimension r]
    exact two_mul_ginibreTriangularDimension_add r
  have hC : c^2 = p⁻¹ := by
    unfold c ginibreStandardGaussianFactor p
    rw [← ENNReal.ofReal_pow (by positivity),inv_pow,Real.sq_sqrt (by positivity),ENNReal.ofReal_inv_of_pos (by positivity)]
  have hp : p≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hpT : p≠⊤ := ENNReal.ofReal_ne_top
  have hS : ENNReal.ofReal (crossoverConeRadialVolumeScale r)=p^b*d⁻¹ := by
    unfold crossoverConeRadialVolumeScale p d b
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (ginibreWeylGaussianMass_pos r)]
  have hCoeff : c^(r*r)*ENNReal.ofReal (crossoverConeRadialVolumeScale r)=d⁻¹*c^r := by
    rw [hS,← hDim,pow_add,pow_mul,hC,← ENNReal.inv_pow]
    calc
      _=((p^b)⁻¹*p^b)*(d⁻¹*c^r) := by ac_rfl
      _=_ := by rw [ENNReal.inv_mul_cancel (pow_ne_zero b hp) (ENNReal.pow_ne_top hpT),one_mul]
  have h := lintegral_crossoverConeInvariantVolume_weyl_scaled k f hf
  have hc0 : c^(r*r)≠0 := pow_ne_zero _ ginibreStandardGaussianFactor_ne_zero
  have hcT : c^(r*r)≠⊤ := ENNReal.pow_ne_top ginibreStandardGaussianFactor_ne_top
  apply (ENNReal.mul_right_inj hc0 hcT).mp
  rw [← mul_assoc,hCoeff]
  exact h

end NHBandPoisson
