module

public import NHBandPoisson.CrossoverBulkRawSchurMark
public import NHBandPoisson.CrossoverBulkPhysicalSchurFactorization
public import NHBandPoisson.CrossoverBulkMicroscopicSchurTail

/-! The unbounded retained mark equals the signed canonical Schur
integral in physical coordinates, with the radial tilt transferred back. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "I" => FlagLowerEntry (k+1)→ℂ
local notation "V" => J×(F×F)→ℝ
local notation "E[" Ω "]" => (J→M)×(Ω×(Fin l→HermitianMatrixCoordinates (k+1)))

set_option maxHeartbeats 3500000 in
theorem integral_crossoverBulkRawSchurMark_id_eq_canonical
    {Ω : Type*} (Z : Ω→V) (b : ℝ) {W : ℝ} (hW : 0<W)
    (hL : 3≤l+1) (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ) (hd : (diagonal d).trace=0)
    (u : G) (p : E[Ω]) (hHerm : ∀ i,(p.1 i).IsHermitian) :
    let Cut := crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ u) Z b
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm p.2.2
    let γ := crossoverCompactDecodedChartIncrements (Z p.2.1)
    let y := ginibreClosedHeightReadout u γ
    let G₀ := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω ↦ u) Z a
    let AU := Complex.exp (crossoverSchurShiftedRadialExponent a d W
      (fun i : J ↦ u*ginibreGroupIntervalProduct γ 0 i.val))
    let v := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)
      (ginibreCyclicCoordinateMatrix (Z p.2.1))).im
    let ρ : ℂ := Real.exp (crossoverBulkShiftedScalarFirstTrace a p.1).re
    (p∈Cut → IsUnit (G₀ z p) ∧ IsUnit (G₀ (fun _ ↦ a) p)) →
    ρ*(∫ s : I,crossoverBulkRawSchurMark Z b W a d (schurFlagUpperOfSpectral d s) id (u,p)
      ∂crossoverMicroscopicStrictSchurMeasure k) =
      if p∈Cut then v*AU*ginibreCanonicalShiftedSchurIntegral a z W x p.1 y else 0 := by
  classical
  intro Cut σ z x γ y G₀ AU v ρ hG
  by_cases hp : p∈Cut
  · rw [if_pos hp,← integral_const_mul]
    have hS : ginibreFrameCloseCoordinates p.2.2=ginibreFrameClosedTangentField x := by
      let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
      exact congrArg ginibreFrameCloseCoordinates (e.apply_symm_apply p.2.2).symm
    let f (s : I) := ginibreCanonicalShiftedSchurIntegrand a z W x p.1 y ((σ:ℂ) • s)
    let Q := G₀ z p/G₀ (fun _ ↦ a) p
    let φ := Complex.exp (crossoverBulkScalarAngularPhase u (Z p.2.1))
    let S := crossoverBulkNormalizedScalarFactor a (ginibreFrameClosedTangentField x) u (Z p.2.1) p.1
    let A (s : I) := schurFlagUpperOfSpectral d s
    let P (s : I) : ℂ := Real.exp (crossoverSourcePositiveShiftedExponent W a (A s) x)
    let D (s : I) := crossoverBulkPhysicalBorderDeterminant a z x y p.1 W (diagonal d) (A s)
    have hExact (s : I) : f s=P s*Q*ρ*φ*S*D s :=
      ginibreCanonicalShiftedSchurIntegrand_eq_bulkPhysicalFactors
        hL a ha d hd W x p.1 hHerm u (Z p.2.1) s (hG hp).1 (hG hp).2
    have hMark (s : I) :
        ρ*crossoverBulkRawSchurMark Z b W a d (A s) id (u,p)=v*AU*f s := by
      unfold crossoverBulkRawSchurMark
      dsimp only [id_eq]
      rw [indicator_of_mem hp,hS]
      change ρ*(((v*(Q*(AU*P s))*φ)*D s)*S)=_
      rw [hExact s]
      ring
    change (∫ s,ρ*crossoverBulkRawSchurMark Z b W a d (A s) id (u,p)
      ∂crossoverMicroscopicStrictSchurMeasure k)=_
    simp_rw [hMark,integral_const_mul]
    congr 1
    rw [ginibreCanonicalShiftedSchurIntegral_eq_microscopic a d hW x p.1 y]
    unfold crossoverMicroscopicStrictSchurMeasure
    rw [integral_smul_measure,Complex.real_smul]
    have hPos : 0≤(Real.pi⁻¹:ℝ) := inv_nonneg.mpr Real.pi_pos.le
    rw [← ENNReal.ofReal_pow hPos,ENNReal.toReal_ofReal (pow_nonneg hPos _)]
    rw [Complex.ofReal_pow,Complex.ofReal_inv]
  · rw [if_neg hp]
    have hz (s : I) : crossoverBulkRawSchurMark Z b W a d (schurFlagUpperOfSpectral d s) id (u,p)=0 := by
      unfold crossoverBulkRawSchurMark
      dsimp only
      rw [indicator_of_notMem hp,mul_zero]
    simp only [hz,integral_zero,mul_zero]

end NHBandPoisson
