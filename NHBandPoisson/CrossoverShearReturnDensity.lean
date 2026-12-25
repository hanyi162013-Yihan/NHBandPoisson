module

public import NHBandPoisson.CrossoverFrameShearRowPath
public import Mathlib.Topology.Algebra.Order.Field

/-! The finite return density is a determinant ratio of the endpoint
covariance matrices, and this ratio is continuous at a nondegenerate limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Kronecker ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

def crossoverGaussianReturnDensityRatio {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) : ℝ :=
  Real.sqrt (A.det/B.det)

theorem tendsto_crossoverGaussianReturnDensityRatio
    {I : Type*} [Fintype I] [DecidableEq I] {ι : Type*} {L : Filter ι}
    {A B : ι→Matrix I I ℝ} {A₀ B₀ : Matrix I I ℝ}
    (hA : Tendsto A L (𝓝 A₀)) (hB : Tendsto B L (𝓝 B₀)) (h : B₀.det≠0) :
    Tendsto (fun n ↦ crossoverGaussianReturnDensityRatio (A n) (B n)) L
      (𝓝 (crossoverGaussianReturnDensityRatio A₀ B₀)) := by
  have hdet : Continuous (Matrix.det : Matrix I I ℝ→ℝ) := continuous_id.matrix_det
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    ((hdet.continuousAt.tendsto.comp hA).div (hdet.continuousAt.tendsto.comp hB) h)

theorem gaussianProperComplexDensity_zero_ratio_eq_crossoverGaussianReturnDensityRatio
    {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    gaussianProperComplexDensity B 0/gaussianProperComplexDensity A 0 =
      crossoverGaussianReturnDensityRatio (gaussianProperComplexRealCovariance A)
        (gaussianProperComplexRealCovariance B) := by
  unfold crossoverGaussianReturnDensityRatio
  rw [Real.sqrt_div (posDef_gaussianProperComplexRealCovariance hA).det_pos.le,
    sqrt_det_gaussianProperComplexRealCovariance hA,sqrt_det_gaussianProperComplexRealCovariance hB,
    gaussianProperComplexDensity_zero,gaussianProperComplexDensity_zero,inv_div_inv]
  have hπ : Real.pi^Fintype.card I≠0 := pow_ne_zero _ Real.pi_ne_zero
  have h₂ : (1/2:ℝ)^Fintype.card I≠0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ hπ,mul_div_mul_left _ _ h₂]

def crossoverShearRowFreePathLaw {k n : ℕ} (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (E : Fin (n+1)→Matrix (Fin k) (Fin k) ℂ) :
    ProbabilityMeasure C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2)) :=
  crossoverGaussianRowDriverLaw (crossoverProperComplexRealMatrixPath (crossoverShearRowPrefixMatrix E))
    (gaussianProperComplexRealCovariance (K ⊗ₖ (1:Matrix (Fin k) (Fin k) ℂ)))

theorem crossoverShearRowFreePathLaw_endpointCrossMoment {k n : ℕ}
    {K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hK : K.PosSemidef)
    (E : Fin (n+1)→Matrix (Fin k) (Fin k) ℂ) :
    let S := K ⊗ₖ (1:Matrix (Fin k) (Fin k) ℂ)
    let Q := gaussianConstraintCovariance S (ginibreRowConstraintMatrix E)
    crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw K E) 1 =
      gaussianProperComplexRealCovariance Q := by
  intro S Q
  let A := crossoverShearRowPrefixMatrix E
  let R := crossoverProperComplexRealMatrixPath A
  let P := gaussianProperComplexRealCovariance S
  have hP : P.PosSemidef :=
    posSemidef_gaussianProperComplexRealCovariance (hK.kronecker Matrix.PosSemidef.one)
  rw [crossoverShearRowFreePathLaw,crossoverMatrixRowEndpointCrossMoment_gaussianDriverLaw R hP]
  change gaussianComplexMatrixRealification (A 1)*P*(gaussianComplexMatrixRealification (A 1))ᵀ=_
  unfold A
  rw [crossoverShearRowPrefixMatrix_one]
  exact gaussianProperComplexRealCovariance_readout S _ _

set_option maxHeartbeats 4300000 in
theorem ginibreRowConstraintDensityRatio_eq_crossoverPathReturnDensity {k n : ℕ}
    {K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hK : K.PosDef)
    (E : Fin (n+1)→Matrix (Fin k) (Fin k) ℂ) (hE : IsUnit (∑ i,E i)) :
    let C (e : Fin (n+1)→Matrix (Fin k) (Fin k) ℂ) :=
      crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw K e) 1
    ginibreRowConstraintDensityRatio K E=crossoverGaussianReturnDensityRatio (C (fun _ ↦ 1)) (C E) := by
  intro C
  let M := Matrix (Fin k) (Fin k) ℂ
  let S := K ⊗ₖ (1:M)
  let B := gaussianConstraintCovariance S (ginibreRowConstraintMatrix E)
  let A := gaussianConstraintCovariance S (ginibreRowConstraintMatrix (fun _ ↦ (1:M)))
  have hS : S.PosDef := hK.kronecker Matrix.PosDef.one
  have hAE : IsUnit (∑ _ : Fin (n+1),(1:M)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hNZ : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have hU : IsUnit ((n+1:ℕ):ℂ) := isUnit_iff_ne_zero.mpr hNZ
    simpa only [map_natCast,mul_one] using hU.map (algebraMap ℂ M)
  have hA : A.PosDef := posDef_ginibreRowConstraintCovariance hS _ hAE
  have hB : B.PosDef := posDef_ginibreRowConstraintCovariance hS E hE
  have hC (e : Fin (n+1)→M) : C e=gaussianProperComplexRealCovariance
      (gaussianConstraintCovariance S (ginibreRowConstraintMatrix e)) :=
    crossoverShearRowFreePathLaw_endpointCrossMoment hK.posSemidef e
  rw [hC,hC,← gaussianProperComplexDensity_zero_ratio_eq_crossoverGaussianReturnDensityRatio hA hB]
  exact (gaussianProperComplexDensity_constraint_ratio K hK E hE).symm

end NHBandPoisson
