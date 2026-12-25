module

public import NHBandPoisson.JointPhaseAngleEnergy
public import NHBandPoisson.JointPhaseGaussianSplit
public import NHBandPoisson.JointPhaseEdgeDegree

/-! The projected shift and normal energy at fixed block angles. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {W n : ℕ}

theorem pathPhaseNoiseColumnCorrection_sub_smul (u : Fin (n+1) → ℝ) (H G : PathPhaseMatrix W n)
    (z : ℂ) (p q : PathPhaseSite W n) :
    pathPhaseNoiseColumnCorrection u (H-z • G) p q=
      pathPhaseNoiseColumnCorrection u H p q-z*pathPhaseNoiseColumnCorrection u G p q := by
  simp only [pathPhaseNoiseColumnCorrection,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_sub]
  have h (i : Fin (n+1)) :
      (Real.sqrt (u i):ℂ)*(z*G (i,0) q)=z*((Real.sqrt (u i):ℂ)*G (i,0) q) := by ring
  rw [Finset.sum_sub_distrib]
  simp_rw [h,← Finset.mul_sum]
  ring

theorem pathPhaseNoiseRowCorrection_sub_smul (t : Fin (n+1) → ℝ) (H G : PathPhaseMatrix W n)
    (z : ℂ) (p q : PathPhaseSite W n) :
    pathPhaseNoiseRowCorrection t (H-z • G) p q=
      pathPhaseNoiseRowCorrection t H p q-z*pathPhaseNoiseRowCorrection t G p q := by
  simp only [pathPhaseNoiseRowCorrection,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_sub]
  have h (i : Fin (n+1)) :
      (Real.sqrt (t i):ℂ)*(z*G p (i,0))=z*((Real.sqrt (t i):ℂ)*G p (i,0)) := by ring
  rw [Finset.sum_sub_distrib]
  simp_rw [h,← Finset.mul_sum]
  ring

theorem pathPhaseProjectNoise_sub_smul (u t : Fin (n+1) → ℝ) (H G : PathPhaseMatrix W n) (z : ℂ) :
    pathPhaseProjectNoise u t (H-z • G)=pathPhaseProjectNoise u t H-z • pathPhaseProjectNoise u t G := by
  ext p q
  by_cases ha : OpenAdjacent p.1 q.1 <;> by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
    simp [pathPhaseProjectNoise,ha,hp,hq,pathPhaseNoiseColumnCorrection_sub_smul,
      pathPhaseNoiseRowCorrection_sub_smul,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  all_goals ring

theorem pathPhaseProjectNoise_smul (u t : Fin (n+1) → ℝ) (G : PathPhaseMatrix W n) (z : ℂ) :
    pathPhaseProjectNoise u t (z • G)=z • pathPhaseProjectNoise u t G := by
  have hzero : pathPhaseProjectNoise u t (0:PathPhaseMatrix W n)=0 := by
    ext p q
    simp [pathPhaseProjectNoise,pathPhaseNoiseColumnCorrection,pathPhaseNoiseRowCorrection]
  have h := pathPhaseProjectNoise_sub_smul u t (0:PathPhaseMatrix W n) G (-z)
  simpa only [neg_smul,sub_neg_eq_add,zero_add,hzero,zero_sub,neg_neg] using h

theorem pathPhaseAmplitudePart_smul (H : PathPhaseMatrix W n) (z : ℂ) :
    pathPhaseAmplitudePart (z • H)=z • pathPhaseAmplitudePart H := rfl

theorem pathPhaseAmplitudeValues_sub (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pathPhaseAmplitudeValues (A-B)=pathPhaseAmplitudeValues A-pathPhaseAmplitudeValues B := rfl

theorem pathPhaseAssembleAmplitude_sub (a b : PathPhaseAmplitudeEntry n → ℂ) :
    pathPhaseAssembleAmplitude (a-b)=pathPhaseAssembleAmplitude a-pathPhaseAssembleAmplitude b := by
  ext i j
  by_cases h : OpenAdjacent i j <;> simp [pathPhaseAssembleAmplitude,h]

theorem pathPhaseAssembleAmplitude_supported (a : PathPhaseAmplitudeEntry n → ℂ) (i j : Fin (n+1))
    (h : ¬OpenAdjacent i j) : pathPhaseAssembleAmplitude a i j=0 := by
  simp [pathPhaseAssembleAmplitude,h]

theorem pathPhaseAmplitudeValues_assembleAmplitude (a : PathPhaseAmplitudeEntry n → ℂ) :
    pathPhaseAmplitudeValues (pathPhaseAssembleAmplitude a)=a := by
  funext p
  simp [pathPhaseAmplitudeValues,pathPhaseAssembleAmplitude,p.property]

theorem pathPhase_directionLengthSq_supported (H : PathPhaseMatrix W n)
    (hH : ∀ p q,¬OpenAdjacent p.1 q.1 → H p q=0) :
    directionLengthSq (pathPhaseSupportedValues H)=‖H‖^2 := by
  rw [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,Finset.sum_comm]
  unfold directionLengthSq pathPhaseSupportedValues
  rw [← Fintype.sum_prod_type (fun p : PathPhaseSite W n × PathPhaseSite W n ↦ ‖H p.1 p.2‖^2)]
  have hSum := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
    (p:=fun p : PathPhaseSite W n × PathPhaseSite W n ↦ OpenAdjacent p.1.1 p.2.1)
    (fun p ↦ ‖H p.1 p.2‖^2)
  simp only [Finset.subtype_univ] at hSum
  rw [hSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : OpenAdjacent p.1.1 p.2.1 <;> simp [h,hH _ _]

theorem pathPhase_directionLengthSq_amplitude (x : PathPhaseAmplitudeEntry n → ℂ) :
    directionLengthSq x=‖pathPhaseAssembleAmplitude x‖^2 := by
  have h := directionLengthSq_pathPhaseAmplitudeValues (pathPhaseAssembleAmplitude x)
    (pathPhaseAssembleAmplitude_supported x)
  rw [pathPhaseAmplitudeValues_assembleAmplitude] at h
  rw [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,Finset.sum_comm]
  exact h

theorem assembleOpen_sub_supported (x y : PathPhaseSupportedEntry W n → ℂ) :
    assembleOpen (x-y)=assembleOpen x-assembleOpen y := by
  ext p q
  by_cases h : OpenAdjacent p.1 q.1 <;> simp [assembleOpen,h]

private theorem pathPhaseMixedColumnNormal_supported (u : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n)
    (p q : PathPhaseSite W n) (h : ¬OpenAdjacent p.1 q.1) : pathPhaseMixedColumnNormal u H p q=0 := by
  simp [pathPhaseMixedColumnNormal,h]

private theorem pathPhaseMixedRowNormal_supported (t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n)
    (p q : PathPhaseSite W n) (h : ¬OpenAdjacent p.1 q.1) : pathPhaseMixedRowNormal t H p q=0 := by
  simp [pathPhaseMixedRowNormal_apply,h]

set_option maxHeartbeats 2100000 in
theorem directionLengthSq_pathPhaseAlignedNormal {J : Type*} [Fintype J] [DecidableEq J]
    (u t : Fin (n+1) → ℝ) (hu : ∀ j,0<u j) (ht : ∀ j,0<t j)
    (B : Matrix (PathPhaseSupportedEntry W n) J ℂ) (hB : (Bᴴ*B).det≠0)
    (hRange : ∀ v : PathPhaseSupportedEntry W n → ℂ,
      (∃ y, B*ᵥy=v) ↔ pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*assembleOpen v=0 ∧
        assembleOpen v*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0)
    (w : Fin (n+1) → ℂ) (hw : ∀ j,‖w j‖≤1) (z : ℂ) :
    let s := pathPhaseSupportedValues (z • pathPhaseAngleShift W w)
    let a := pathPhaseAmplitudeValues (z • Matrix.diagonal w)
    let P := kernelCoordinateProjection B
    let Q := kernelCoordinateProjection (pathPhaseAmplitudeBasis u t)
    directionLengthSq (s-P*ᵥs)=directionLengthSq (a-Q*ᵥa)+‖z‖^2*
      (∑ j,(1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j)) := by
  intro s a P Q
  let U := pathPhaseAngleShift W w
  let C := pathPhaseMixedColumnNormal u U
  let R := pathPhaseMixedRowNormal t U
  let D := pathPhaseAssembleAmplitude (a-Q*ᵥa)
  have hU : assembleOpen s=z • U := by
    apply pathPhase_assembleOpen_supportedValues
    intro p q h
    simp [U,pathPhaseAngleShift_supported w p q h]
  have hp : assembleOpen (P*ᵥs)=
      pathPhaseLiftMatrix W (pathPhaseAssembleAmplitude (Q*ᵥa))+z • pathPhaseProjectNoise u t U := by
    rw [pathPhaseAlignedProjection_eq u t hu ht B hB hRange s]
    simp only [hU,pathPhaseAmplitudePart_smul,pathPhaseAmplitudePart_angleShift,pathPhaseProjectNoise_smul]
    rfl
  have hDecomp : z • U=pathPhaseLiftMatrix W (z • Matrix.diagonal w)+
      z • pathPhaseProjectNoise u t U+z • (C+R) := by
    have h := pathPhase_eq_amplitude_add_noise_add_mixedNormal u t U
      (pathPhaseAngleShift_supported w)
    rw [show pathPhaseAmplitudePart U=Matrix.diagonal w from pathPhaseAmplitudePart_angleShift w] at h
    have hz := congrArg (fun H : PathPhaseMatrix W n ↦ z • H) h
    simp only [smul_add,← pathPhaseLiftMatrix_smul] at hz
    exact hz.trans (by unfold C R; rw [smul_add]; abel)
  have hD : D=z • Matrix.diagonal w-pathPhaseAssembleAmplitude (Q*ᵥa) := by
    unfold D
    rw [pathPhaseAssembleAmplitude_sub,pathPhaseAssembleAmplitude_values]
    intro i j hj
    have hne : i≠j := fun h ↦ hj (Or.inl h)
    simp [Matrix.diagonal_apply_ne _ hne]
  have hE : assembleOpen (s-P*ᵥs)=pathPhaseLiftMatrix W D+z • (C+R) := by
    rw [assembleOpen_sub_supported,hU,hp,hDecomp,hD,pathPhaseLiftMatrix_sub]
    abel
  have hN (v : PathPhaseSupportedEntry W n → ℂ) :
      directionLengthSq v=‖assembleOpen v‖^2 := by
    rw [← pathPhase_directionLengthSq_supported (assembleOpen v) (pathPhase_assembleOpen_support v),
      pathPhase_supportedValues_assembleOpen]
  rw [hN,hE,norm_sq_pathPhaseAngleShift_normalParts u t hu ht w hw,
    pathPhase_directionLengthSq_amplitude (a-Q*ᵥa)]

end NHBandPoisson
