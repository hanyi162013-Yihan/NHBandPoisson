module

public import NHBandPoisson.GinibreAngularHessianFactor
public import NHBandPoisson.GinibreFrameTangentPartitionProduct
public import NHBandPoisson.GaussianQuadraticLebesgueVolume

/-! The scalar tangent energy in pinned height coordinates has the
principal minor of the cyclic Hessian as its precision. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def ginibrePinnedTangentHessian (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (ginibreAngularHessianMatrix (n+1) q).submatrix Fin.succ Fin.succ

theorem flatScorePrecision_eq_cycleAverage (n : ℕ) (q : ℝ) :
    flatScorePrecision q n=
      (1/3:ℝ) • (1+(1-2*q) • ginibreCycleAveragingMatrix n) := by
  apply Matrix.mulVec_injective
  funext x i
  simp only [flatScorePrecision_mulVec,flatScoreLinear_apply,ginibreCycleAveragingMatrix,
    ginibreCyclicShiftMatrix,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.transpose_permMatrix,Matrix.permMatrix_mulVec,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,Function.comp_apply,show ((finRotate n).symm)⁻¹=finRotate n from rfl]
  ring

private theorem ginibreAngularHessianMatrix_eq_difference (n : ℕ) (q : ℝ) :
    let A := (1 : Matrix (Fin n) (Fin n) ℝ)-ginibreCyclicShiftMatrix n
    ginibreAngularHessianMatrix n q=Aᵀ*flatScorePrecision q n*A := by
  let S := ginibreCyclicShiftMatrix n
  let A := (1 : Matrix (Fin n) (Fin n) ℝ)-S
  let P := ginibreCycleAveragingMatrix n
  let H := flatScorePrecision q n
  have hSL : Sᵀ*S=1 := ginibreCyclicShiftMatrix_transpose_mul n
  have hSR : S*Sᵀ=1 := ginibreCyclicShiftMatrix_mul_transpose n
  have hLap : (1-P)=(1/3:ℝ) • (Aᵀ*A) := by
    simp only [P,ginibreCycleAveragingMatrix,← show S=ginibreCyclicShiftMatrix n from rfl,
      A,Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,hSL]
    module
  have hComm : Commute A H := by
    change A*H=H*A
    rw [show H=_ from flatScorePrecision_eq_cycleAverage n q]
    simp only [ginibreCycleAveragingMatrix,← show S=ginibreCyclicShiftMatrix n from rfl,
      A,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hSL,hSR]
    module
  change (1-P)*(1+(1-2*q) • P)=Aᵀ*H*A
  rw [hLap,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_smul,← Matrix.mul_smul,
    ← flatScorePrecision_eq_cycleAverage n q,hComm.eq,← Matrix.mul_assoc]

private theorem dotProduct_pinnedTangentHessian {n : ℕ} (q : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ginibrePinnedTangentHessian n q *ᵥ x =
      pinnedRealProfile x ⬝ᵥ ginibreAngularHessianMatrix (n+1) q *ᵥ pinnedRealProfile x := by
  unfold ginibrePinnedTangentHessian
  simp only [dotProduct,Matrix.mulVec,Matrix.submatrix_apply]
  rw [Fin.sum_univ_succ]
  simp only [pinnedRealProfile_at_zero,pinnedRealProfile_succ,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [pinnedRealProfile_at_zero,pinnedRealProfile_succ,mul_zero,zero_add]

private theorem quadraticRingEnergy_comp_finRotate {n : ℕ} (q : ℝ) (y : Fin n → ℝ) :
    quadraticRingEnergy q (y ∘ finRotate n)=quadraticRingEnergy q y := by
  simp only [quadraticRingEnergy_eq,Function.comp_apply,Equiv.apply_symm_apply]
  rw [Equiv.sum_comp (finRotate n) (fun i ↦ y i^2)]
  have h := Equiv.sum_comp (finRotate n) (fun i ↦ (y i-y ((finRotate n).symm i))^2)
  simp only [Equiv.symm_apply_apply] at h
  rw [h]

theorem quadraticRingEnergy_pinnedIncrementEquiv_eq_tangentHessian {n : ℕ}
    (q : ℝ) (x : Fin n → ℝ) :
    quadraticRingEnergy q (pinnedIncrementEquiv n x).val =
      (x ⬝ᵥ ginibrePinnedTangentHessian n q *ᵥ x)/2 := by
  let S := ginibreCyclicShiftMatrix (n+1)
  let A := (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)-S
  let H := flatScorePrecision q (n+1)
  let y := pinnedRealProfile x
  let z := A *ᵥ y
  have hInc : (pinnedIncrementEquiv n x).val=z ∘ finRotate (n+1) := by
    funext i
    rw [pinnedIncrementEquiv_val,logMassIncrements]
    simp only [z,A,S,ginibreCyclicShiftMatrix,Matrix.sub_mulVec,Matrix.one_mulVec,
      Matrix.permMatrix_mulVec,Pi.sub_apply,Function.comp_apply,Equiv.symm_apply_apply,y]
  rw [hInc,quadraticRingEnergy_comp_finRotate,dotProduct_pinnedTangentHessian,
    ginibreAngularHessianMatrix_eq_difference]
  change quadraticRingEnergy q z=(y ⬝ᵥ (Aᵀ*H*A) *ᵥ y)/2
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
  change quadraticRingEnergy q z=(H *ᵥ z ⬝ᵥ z)/2
  rw [dotProduct_comm,flatScorePrecision_mulVec]
  rfl

theorem posDef_ginibrePinnedTangentHessian {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ)
    (hδ' : δ≤1) (hBulk : q≤1-δ) (n : ℕ) :
    (ginibrePinnedTangentHessian n q).PosDef := by
  have hH := posDef_flatScorePrecision hq hδ hδ' hBulk (n+1)
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · unfold ginibrePinnedTangentHessian
    apply Matrix.IsHermitian.submatrix
    rw [ginibreAngularHessianMatrix_eq_difference]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_conjTranspose_mul_mul _ hH.isHermitian
  · intro x hx
    let z := (pinnedIncrementEquiv n x).val
    have hz : z≠0 := by
      intro hz
      apply hx
      apply (pinnedIncrementEquiv n).injective
      rw [map_zero]
      exact Subtype.ext hz
    have hPos := hH.dotProduct_mulVec_pos hz
    change 0<z ⬝ᵥ flatScorePrecision q (n+1) *ᵥ z at hPos
    rw [flatScorePrecision_mulVec] at hPos
    have hEq := quadraticRingEnergy_pinnedIncrementEquiv_eq_tangentHessian q x
    change (z ⬝ᵥ flatScoreLinear q (n+1) z)/2=_ at hEq
    change 0<x ⬝ᵥ ginibrePinnedTangentHessian n q *ᵥ x
    linarith only [hEq,hPos]

theorem ginibreScalarTangentPartition_eq_pinnedDet {n : ℕ} {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    ginibreScalarTangentPartition n q W =
      ENNReal.ofReal ((Real.sqrt (ginibrePinnedTangentHessian n q).det)⁻¹*
        (Real.sqrt (2*Real.pi/W))^n) := by
  unfold ginibreScalarTangentPartition
  rw [lintegral_pinnedIncrementMeasure (measurable_quadraticRingIncrementWeight q W (n+1))]
  simp only [quadraticRingIncrementWeight,quadraticRingEnergy_pinnedIncrementEquiv_eq_tangentHessian]
  simpa only [Fintype.card_fin,mul_div_assoc] using
    (lintegral_exp_neg_gaussianQuadratic (posDef_ginibrePinnedTangentHessian hq hδ hδ' hBulk n) hW)

end NHBandPoisson
