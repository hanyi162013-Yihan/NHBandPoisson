module

public import NHBandPoisson.GinibreCayleyFiberIntegral
public import NHBandPoisson.GinibreHermitianBorder
public import NHBandPoisson.GinibreHermitianRealVolume
public import NHBandPoisson.GinibreCayleyHaarMeasure

/-! The Cayley volume satisfies an exact rank recurrence. The
determinant from the complex border integral reduces the power of
the leading Cayley determinant by one. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def ginibreHermitianCayleyWeight {n : ℕ} (x : HermitianMatrixCoordinates n) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖(ginibreCayleyDenominator (hermitianMatrixOfCoordinates x)).det‖^2)^(-(n:ℝ)))

theorem measurable_ginibreHermitianCayleyWeight (n : ℕ) :
    Measurable (@ginibreHermitianCayleyWeight n) := by
  have hA : Continuous (fun x : HermitianMatrixCoordinates n ↦
      ginibreCayleyDenominator (hermitianMatrixOfCoordinates x)) :=
    continuous_const.sub ((continuous_const_smul Complex.I).comp (continuous_hermitianMatrixOfCoordinates n))
  have hp : Measurable (fun t : ℝ ↦ t^(-(n:ℝ))) := by fun_prop
  exact ENNReal.measurable_ofReal.comp (hp.comp (hA.matrix_det.measurable.norm.pow_const (2:ℕ)))


theorem ginibreCayleyUnitaryMeasure_univ_eq_hermitian (n : ℕ) :
    ginibreCayleyUnitaryMeasure n univ =
      ∫⁻ x : HermitianMatrixCoordinates n, ginibreHermitianCayleyWeight x := by
  rw [ginibreCayleyUnitaryMeasure,Measure.map_apply (measurable_ginibreCayleyCoordinateUnitary) MeasurableSet.univ,
    preimage_univ,ginibreCayleyCoordinateMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← (volume_preserving_ginibreHermitianRealVolumeEquiv n).lintegral_comp (measurable_ginibreHermitianCayleyWeight n)]
  refine lintegral_congr fun x ↦ ?_
  unfold ginibreCayleyCoordinateDensity ginibreCayleyDensity ginibreHermitianCayleyWeight
  rw [ginibreHermitianCoordinateMap_apply,ginibreHermitianRealCoordinates_eq_realVolumeEquiv,
    Real.rpow_neg (by positivity),Real.rpow_natCast,pow_mul]

variable {n : ℕ}
local notation "X" => HermitianMatrixCoordinates n
local notation "Y" => HermitianMatrixCoordinates (n+1)
local notation "V" => (Fin n → ℂ)

private theorem ginibreHermitianCayleyWeight_last_fibre (x : X) :
    let E := hermitianLastCoordinateSplitEquiv n
    (∫⁻ z : V, ∫⁻ t : ℝ, ginibreHermitianCayleyWeight (E.symm (t,(z,x)))) =
      ginibreHermitianCayleyWeight x*ENNReal.ofReal (Real.pi^(n+1)/(4^n*(n.factorial:ℝ))) := by
  intro E
  let H := hermitianMatrixOfCoordinates x
  let D := ginibreCayleyDenominator H
  let b := ‖D.det‖^2
  let p := (n:ℝ)+1
  let r := ∫⁻ t : ℝ, ENNReal.ofReal ((1+t^2)^(-p))
  let c := ∫⁻ z : V, ENNReal.ofReal ((1+∑ i, ‖z i‖^2)^(-(2*(n:ℝ)+1)))
  have hH : H.IsHermitian := isHermitian_hermitianMatrixOfCoordinates x
  have hb : 0 < b := sq_pos_of_pos
    (norm_pos_iff.mpr (isUnit_det_ginibreCayleyDenominator H hH).ne_zero)
  let w (z : V) := (((ginibreCayleyVectorColumn z)ᴴ*D⁻¹*ginibreCayleyVectorColumn z) 0 0).im
  have hF (z : V) (t : ℝ) :
      ginibreHermitianCayleyWeight (E.symm (t,(z,x))) =
        ENNReal.ofReal (b^(-p)) * ENNReal.ofReal
          (((1+ginibreCayleyEllipticQuadratic H z)^2+(t-w z)^2)^(-p)) := by
    let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
    let A := hermitianMatrixOfCoordinates (E.symm (t,(z,x)))
    have hA : A.submatrix e e = ginibreCayleyBorderHermitian H (ginibreCayleyVectorColumn z) t :=
      hermitianMatrixOfCoordinates_splitLast x z t
    have hL : (ginibreCayleyDenominator A).submatrix e e =
        1-Complex.I • ginibreCayleyBorderHermitian H (ginibreCayleyVectorColumn z) t := by
      change (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).submatrix e e -
        Complex.I • A.submatrix e e = _
      rw [Matrix.submatrix_one_equiv,hA]
    unfold ginibreHermitianCayleyWeight
    rw [Nat.cast_succ]
    change ENNReal.ofReal ((‖(ginibreCayleyDenominator A).det‖^2)^(-p))=_
    rw [← Matrix.det_submatrix_equiv_self e (ginibreCayleyDenominator A),hL,norm_sq_det_ginibreCayleyBorder _ _ _ hH]
    rw [Real.mul_rpow (sq_nonneg _) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
    rfl
  have hEach (z : V) : (∫⁻ t : ℝ, ginibreHermitianCayleyWeight (E.symm (t,(z,x)))) =
      (ENNReal.ofReal (b^(-p))*r)*ENNReal.ofReal ((1+ginibreCayleyEllipticQuadratic H z)^(-(2*(n:ℝ)+1))) := by
    simp_rw [hF]
    have ha : 0 < 1+ginibreCayleyEllipticQuadratic H z := by
      linarith only [ginibreCayleyEllipticQuadratic_nonneg H hH z]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ginibreCayleyDiagonal_fiber ha]
    change ENNReal.ofReal (b^(-p)) * (ENNReal.ofReal ((1+ginibreCayleyEllipticQuadratic H z)^(1-2*p))*r)=_
    rw [show 1-2*p=-(2*(n:ℝ)+1) by unfold p; ring,mul_comm _ r,← mul_assoc]
  simp_rw [hEach]
  have hr : r ≠ ∞ := by
    unfold r
    rw [lintegral_ginibreCayleyRealRadial (by unfold p; linarith [Nat.cast_nonneg (α:=ℝ) n])]
    exact ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr),lintegral_ginibreCayleyEllipticRadial H hH]
  change (ENNReal.ofReal (b^(-p))*r)*(ENNReal.ofReal b*c)=_
  have hPow : ENNReal.ofReal (b^(-p))*ENNReal.ofReal b =
      ENNReal.ofReal (b^(-(n:ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
    congr 1
    calc
      _ = b^(-p)*b^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb,show -p+1=-(n:ℝ) by unfold p; ring]
  rw [show (ENNReal.ofReal (b^(-p))*r)*(ENNReal.ofReal b*c) =
    (ENNReal.ofReal (b^(-p))*ENNReal.ofReal b)*(r*c) by ac_rfl,hPow]
  simpa only [ginibreHermitianCayleyWeight,b,D,H] using congrArg
    (fun v : ℝ≥0∞ ↦ ENNReal.ofReal (b^(-(n:ℝ)))*v) (lintegral_ginibreCayleyRadial_step n)

theorem ginibreCayleyUnitaryMeasure_univ_succ (n : ℕ) :
    ginibreCayleyUnitaryMeasure (n+1) univ =
      ginibreCayleyUnitaryMeasure n univ*ENNReal.ofReal (Real.pi^(n+1)/(4^n*(n.factorial:ℝ))) := by
  let e := hermitianLastCoordinateSplitEquiv n
  let f (p : ℝ × ((Fin n → ℂ) × HermitianMatrixCoordinates n)) := ginibreHermitianCayleyWeight (e.symm p)
  have hf : Measurable f := (measurable_ginibreHermitianCayleyWeight (n+1)).comp e.symm.measurable
  have he : MeasurePreserving e.symm volume volume :=
    (volume_preserving_hermitianLastCoordinateSplitEquiv n).symm e
  have hOuter : Measurable (fun p : (Fin n → ℂ) × HermitianMatrixCoordinates n ↦ ∫⁻ t : ℝ, f (t,p)) := hf.lintegral_prod_left'
  rw [ginibreCayleyUnitaryMeasure_univ_eq_hermitian (n+1),← he.lintegral_comp
    (measurable_ginibreHermitianCayleyWeight (n+1))]
  change (∫⁻ p : ℝ × ((Fin n → ℂ) × HermitianMatrixCoordinates n), f p)=_
  have hSwap₁ : (∫⁻ p : ℝ × ((Fin n → ℂ) × HermitianMatrixCoordinates n), f p) =
      ∫⁻ p : (Fin n → ℂ) × HermitianMatrixCoordinates n, ∫⁻ t : ℝ, f (t,p) :=
    lintegral_prod_symm' f hf
  have hSwap₂ : (∫⁻ p : (Fin n → ℂ) × HermitianMatrixCoordinates n, ∫⁻ t : ℝ, f (t,p)) =
      ∫⁻ x : HermitianMatrixCoordinates n, ∫⁻ z : Fin n → ℂ, ∫⁻ t : ℝ, f (t,(z,x)) :=
    lintegral_prod_symm' _ hOuter
  rw [hSwap₁,hSwap₂]
  simp_rw [show ∀ x : HermitianMatrixCoordinates n, (∫⁻ z : (Fin n → ℂ), ∫⁻ t : ℝ, f (t,(z,x))) =
    ginibreHermitianCayleyWeight x*ENNReal.ofReal (Real.pi^(n+1)/(4^n*(n.factorial:ℝ))) from
    ginibreHermitianCayleyWeight_last_fibre]
  rw [lintegral_mul_const _ (measurable_ginibreHermitianCayleyWeight n),
    ginibreCayleyUnitaryMeasure_univ_eq_hermitian n]

end NHBandPoisson
