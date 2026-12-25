module

public import NHBandPoisson.GaussianProperComplexDensity
public import NHBandPoisson.GinibreFrameClosingRowWeights
public import NHBandPoisson.GinibreRowConstraintDensityRatio

/-! Frozen closing weights give an independent proper complex
Gaussian residual and an explicit density ratio at zero. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

section FrozenRank

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "M" => Matrix I I ℂ

theorem ginibreFrameFrozenRow_regression (K : Matrix J J ℂ) (hK : K.PosDef)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) :
    let E := ginibreFrameClosingRowWeight a x
    let S := K ⊗ₖ (1:M)
    let A := ginibreRowConstraintMatrix E
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    let Q := gaussianMatrixReadout (gaussianComplexMatrixRealification A)
    (gaussianConstraintCovariance S A).PosDef ∧
      IndepFun (fun z ↦ (R z).ofLp) (fun z ↦ (Q z).ofLp) (gaussianProperComplex S) ∧
      (gaussianProperComplex S).map R=gaussianProperComplex (P*S*Pᴴ) ∧
      (gaussianProperComplex S).map Q=gaussianProperComplex (∑ i, ∑ j, K i j • ((E i)ᴴ*E j)) ∧
      (S-P*S*Pᴴ).PosSemidef := by
  intro E S A P R Q
  have hE : IsUnit (∑ i, E i) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_sum_ginibreFrameClosingRowWeight a x)
  have hS : S.PosDef := hK.kronecker Matrix.PosDef.one
  have hC : (gaussianConstraintCovariance S A).PosDef :=
    posDef_ginibreRowConstraintCovariance hS E hE
  refine ⟨hC,indepFun_gaussianProperComplex_residual_constraint hS.posSemidef A hC,
    gaussianProperComplex_map_matrix hS.posSemidef P,?_,
    gaussianConstraintResidual_covariance_le hS.posSemidef hC⟩
  have h := gaussianProperComplex_map_matrix hS.posSemidef A
  change (gaussianProperComplex S).map Q=gaussianProperComplex (gaussianConstraintCovariance S A) at h
  rw [show gaussianConstraintCovariance S A=_ from ginibreRowConstraintCovariance_eq_sum K E] at h
  exact h

end FrozenRank

theorem gaussianProperComplexDensity_constraint_ratio {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]
    (K : Matrix J J ℂ) (hK : K.PosDef) (E : J → Matrix I I ℂ)
    (hE : IsUnit (∑ i, E i)) :
    let S := K ⊗ₖ (1:Matrix I I ℂ)
    let weighted := gaussianConstraintCovariance S (ginibreRowConstraintMatrix E)
    let additive := gaussianConstraintCovariance S (ginibreRowConstraintMatrix (fun _ : J ↦ (1:Matrix I I ℂ)))
    gaussianProperComplexDensity weighted 0 / gaussianProperComplexDensity additive 0 =
      ginibreRowConstraintDensityRatio K E := by
  intro S weighted additive
  have hS : S.PosDef := hK.kronecker Matrix.PosDef.one
  have hC := posDef_ginibreRowConstraintCovariance hS E hE
  let t := ∑ i, ∑ j, K i j
  have hT : (0:ℂ)<t := by
    have hOne : (fun _ : J ↦ (1:ℂ))≠0 := by
      intro he
      exact one_ne_zero (congrFun he (Classical.arbitrary J))
    have h := hK.dotProduct_mulVec_pos hOne
    simpa only [t,Matrix.mulVec,dotProduct,Pi.star_apply,star_one,mul_one,one_mul] using h
  have hRe : (t.re:ℂ)=t := by
    have hi := (Complex.nonneg_iff.mp (show 0≤t from hT.le)).2
    exact Complex.ext (Complex.ofReal_re _) (by simpa only [Complex.ofReal_im] using hi)
  have hA : additive.det.re=t.re^Fintype.card I := by
    rw [show additive=t • (1:Matrix I I ℂ) from ginibreRowConstraintCovariance_additive K,
      Matrix.det_smul,Matrix.det_one,mul_one,← hRe,← Complex.ofReal_pow]
    simp only [Complex.ofReal_re]
  have hTr : 0<t.re := by
    have h := (Complex.nonneg_iff.mp (show 0≤t from hT.le)).1
    refine lt_of_le_of_ne h ?_
    intro hz
    apply hT.ne'
    calc
      t = (t.re:ℂ) := hRe.symm
      _ = 0 := by rw [← hz,Complex.ofReal_zero]
  have hπ : Real.pi^Fintype.card I≠0 := pow_ne_zero _ Real.pi_ne_zero
  have ht : t.re^Fintype.card I≠0 := pow_ne_zero _ hTr.ne'
  have hw : weighted.det.re≠0 := by
    have hW : 0<weighted.det := hC.det_pos
    intro hz
    have hi := (Complex.nonneg_iff.mp hW.le).2.symm
    exact hW.ne' (Complex.ext (hz.trans Complex.zero_re.symm) (hi.trans Complex.zero_im.symm))
  simp only [gaussianProperComplexDensity_zero,hA]
  change (Real.pi^Fintype.card I*weighted.det.re)⁻¹/
    (Real.pi^Fintype.card I*t.re^Fintype.card I)⁻¹=t.re^Fintype.card I/weighted.det.re
  field_simp

end NHBandPoisson
