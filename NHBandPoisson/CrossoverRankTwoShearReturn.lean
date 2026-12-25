module

public import NHBandPoisson.CrossoverBrownianScalarReturnLaw
public import NHBandPoisson.CrossoverBrownianShearGramCovariance
public import NHBandPoisson.CrossoverTriangularWeightPath

/-! In the first nontrivial Cholesky rank step the determinant
return weight is the scalar inverse exponential average. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ComplexConjugate Interval

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "R" => Matrix (Fin 1×Fin 2) (Fin 1×Fin 2) ℝ
local notation "V" => C(unitInterval,EuclideanSpace ℝ (Fin 1×Fin 2))

private theorem pos_crossoverScalarShearGram (p : P) :
    0<(∫ x : ℝ in (0:ℝ)..1,Real.exp (2*p (projIcc 0 1 zero_le_one x))) := by
  have h : Continuous (fun x : ℝ ↦ Real.exp (2*p (projIcc 0 1 zero_le_one x))) :=
    Real.continuous_exp.comp (continuous_const.mul (p.continuous.comp continuous_projIcc))
  apply intervalIntegral.integral_pos zero_lt_one h.continuousOn
  · exact fun x _ ↦ Real.exp_nonneg _
  · exact ⟨0,by norm_num,Real.exp_pos _⟩

set_option maxHeartbeats 7900000 in
theorem crossoverBrownianShearFiber_finOne_return {T : ℝ} (hT : 0<T)
    (w : unitInterval→M) (hw : Continuous w) (p : P)
    (hDiag : ∀ t,w t 0 0=(Real.exp (p t):ℂ)) {Q : ProbabilityMeasure V}
    (hQ : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw 1 m T w) atTop (𝓝 Q)) :
    crossoverGaussianReturnDensityRatio (T • (1:R)) (crossoverMatrixRowEndpointCrossMoment Q 1)=
      crossoverBrownianScalarReturn p := by
  let b := ∫ x : ℝ in (0:ℝ)..1,Real.exp (2*p (projIcc 0 1 zero_le_one x))
  have hW (t : unitInterval) : w t=(Real.exp (p t):ℂ) • (1:M) := by
    ext i j
    rw [Subsingleton.elim i (0:Fin 1),Subsingleton.elim j (0:Fin 1)]
    simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using hDiag t
  have hA (t : unitInterval) : (w t)ᴴ*w t=(Real.exp (2*p t):ℂ) • (1:M) := by
    rw [hW,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← Complex.ofReal_mul,← Real.exp_add]
    rw [two_mul]
  have hB (t : unitInterval) :
      gaussianComplexMatrixRealification ((w t)ᴴ*w t)=Real.exp (2*p t) • (1:R) := by
    rw [hA,gaussianComplexMatrixRealification_real_smul,gaussianComplexMatrixRealification_one]
  have hGram : crossoverBrownianShearIntegratedGram 1 w=b • (1:R) := by
    ext i j
    simp_rw [crossoverBrownianShearIntegratedGram,Matrix.of_apply,hB,Matrix.smul_apply,smul_eq_mul]
    rw [intervalIntegral.integral_mul_const]
  rw [crossoverBrownianShearFiber_return_density 1 hT w hw hQ,hGram,Matrix.det_smul,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,one_mul,Matrix.det_one,mul_one,← inv_pow]
  exact Real.sqrt_sq (inv_nonneg.mpr (pos_crossoverScalarShearGram p).le)

theorem crossoverRankTwoShearReturn_integral_eq_one {T : ℝ} (hT : 0<T)
    (c : C(unitInterval,Fin 1→Fin 1→ℂ)) (Q : P×P→ProbabilityMeasure V)
    (hQ : ∀ p : P×P,
      let x : C(unitInterval,Fin 1→ℝ) :=
        ⟨fun t _ ↦ p.2 t,continuous_pi fun _ ↦ p.2.continuous⟩
      let w (t : unitInterval) := crossoverTriangularShearWeight 1 (((x,c),p.1),t)
      Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw 1 m (T/2) w) atTop (𝓝 (Q p))) :
    (∫ p : P×P,crossoverGaussianReturnDensityRatio ((T/2) • (1:R))
      (crossoverMatrixRowEndpointCrossMoment (Q p) 1)
      ∂(crossoverBrownianBridgePathLaw (T/4):Measure P).prod
        (crossoverBrownianBridgePathLaw (T/4):Measure P))=1 := by
  have h (p : P×P) : crossoverGaussianReturnDensityRatio ((T/2) • (1:R))
      (crossoverMatrixRowEndpointCrossMoment (Q p) 1)=crossoverBrownianScalarReturn (p.1-p.2) := by
    let x : C(unitInterval,Fin 1→ℝ) :=
      ⟨fun t _ ↦ p.2 t,continuous_pi fun _ ↦ p.2.continuous⟩
    let w (t : unitInterval) := crossoverTriangularShearWeight 1 (((x,c),p.1),t)
    have hw : Continuous w :=
      (continuous_crossoverTriangularShearWeight 1).comp (continuous_const.prodMk continuous_id)
    have hDiag (t : unitInterval) : w t 0 0=(Real.exp ((p.1-p.2) t):ℂ) :=
      (crossoverTriangularShearWeight_lower_and_diag 1 (((x,c),p.1),t)).2 0
    exact crossoverBrownianShearFiber_finOne_return (half_pos hT) w hw (p.1-p.2) hDiag (hQ p)
  simp_rw [h]
  exact integral_crossoverBrownianScalarReturn_sub_eq_one (by positivity) (by positivity)

end NHBandPoisson
