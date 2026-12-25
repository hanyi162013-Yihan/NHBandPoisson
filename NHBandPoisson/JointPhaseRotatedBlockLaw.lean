module

public import NHBandPoisson.JointPhaseAmplitudeDiagonal
public import NHBandPoisson.JointPhaseMixedOutputBasis
public import NHBandPoisson.JointPhaseDetLaurent

/-! The determinant in the physical rotated phase model is the
determinant of the edge-coordinate blocks up to the fixed frame factor. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseRotatedSampleMatrix (W : ℕ) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (y : Fin n → ℂ) (w ε : Fin (n+1) → ℂ) (x : PathPhaseNoiseSample W n) : PathPhaseMatrix W n :=
  pathPhaseLiftMatrix W (pathPhaseAugmentedAmplitude u t (fun e ↦ ε e.castSucc*y e))+
    pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseNonamplitudeSample W u t z w x)

theorem pathPhaseRotatedSampleMatrix_eq_blocks (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i)
    (z : ℂ) (y : Fin n → ℂ) (w ε : Fin (n+1) → ℂ) (x : PathPhaseNoiseSample W n) :
    let L := pathPhaseAmplitudeAnalysis u (pathPhaseEdgeScale u t)
    let R := (pathPhaseAmplitudeAnalysis t (fun _ ↦ 1))ᵀ
    let H := pathPhaseNonamplitudeSample W u t z w x
    Matrix.fromBlocks L 0 0 1*pathPhaseSplitMatrix (pathPhaseRotatedSampleMatrix W u t z y w ε x)*
      Matrix.fromBlocks R 0 0 1=
      pathPhaseRotatedBlocks Prod.fst y 1 (L*pathPhaseSplitMixedOutput H)
        (pathPhaseSplitMixedInput H*R) (pathPhaseSplitTransverse H) ε := by
  intro L R H
  have hA := pathPhaseAmplitudeAnalysis_augmentedAmplitude u t hu ht (fun e ↦ ε e.castSucc*y e)
  have hH : ∀ i j : Fin (n+1), H (i,0) (j,0)=0 := pathPhaseNonamplitudeSample_amplitude_zero u t z w x
  unfold pathPhaseRotatedSampleMatrix pathPhaseRotatedBlocks
  rw [pathPhaseSplitMatrix_add,pathPhaseSplitMatrix_lift,pathPhaseSplitMatrix_mixedColumnRotation _ ε hH]
  simp only [Matrix.fromBlocks_add,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_one,Matrix.one_mul,zero_add,add_zero,← Matrix.mul_assoc]
  rw [show L*pathPhaseAugmentedAmplitude u t (fun e ↦ ε e.castSucc*y e)*R=
    pathPhaseEdgeDiagonal (fun e ↦ ε e.castSucc*y e) 1 from hA]
  rfl

theorem exists_pathPhaseRotatedSampleMatrix_detLaurent (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (z : ℂ) (y : Fin n → ℂ) (w : Fin (n+1) → ℂ) :
    ∃ C>0, ∀ x : PathPhaseNoiseSample W n,
      ∃ c : (Finset (Fin n) × Finset (Fin n)) → ℂ,
        ∀ ε : Fin (n+1) → ℂ, (∀ j, ‖ε j‖₊=1) → ∀ θ : Fin n → PhaseAngleCircle,
        (∀ e, pathPhaseRelative ε e=phaseOnAngle (θ e)) →
        ‖(pathPhaseRotatedSampleMatrix W u t z y w ε x).det‖^4=
          C*‖phaseCircleLaurentPolynomial c pathPhasePairExponent θ‖^2 := by
  let L := pathPhaseAmplitudeAnalysis u (pathPhaseEdgeScale u t)
  let R := (pathPhaseAmplitudeAnalysis t (fun _ ↦ 1))ᵀ
  let D := (‖L.det‖*‖R.det‖)^4
  have hL : L.det≠0 := det_pathPhaseAmplitudeAnalysis_ne_zero _ _ hu (pathPhaseEdgeScale_ne_zero u t hu ht)
  have hR : R.det≠0 := by
    rw [show R.det=(pathPhaseAmplitudeAnalysis t (fun _ ↦ 1)).det from Matrix.det_transpose _]
    exact det_pathPhaseAmplitudeAnalysis_ne_zero _ _ ht (fun _ ↦ one_ne_zero)
  have hD : 0<D := pow_pos (mul_pos (norm_pos_iff.mpr hL) (norm_pos_iff.mpr hR)) _
  refine ⟨D⁻¹,inv_pos.mpr hD,fun x ↦ ?_⟩
  let H := pathPhaseNonamplitudeSample W u t z w x
  let E := L*pathPhaseSplitMixedOutput H
  let F := pathPhaseSplitMixedInput H*R
  let Z := pathPhaseSplitTransverse H
  have hColumn (q : PathPhaseTransverseSite W n) :
      (∑ i, (Real.sqrt (u i):ℂ)*H (i,0) (q.1,q.2.succ))=0 :=
    pathPhaseNonamplitudeSample_mixedColumn_constraint u t hu z w x _ (Fin.succ_ne_zero _)
  have hLast (q : PathPhaseTransverseSite W n) : E (Fin.last n) q=0 :=
    pathPhaseAmplitudeAnalysis_mixedOutput_last u _ H q (hColumn q)
  have hNear (e : Fin n) (q : PathPhaseTransverseSite W n) (h : E e.castSucc q≠0) :
      q.1=e.castSucc ∨ q.1=e.succ :=
    pathPhaseAmplitudeAnalysis_mixedOutput_near u _ H e q
      (fun i hi ↦ pathPhaseNonamplitudeSample_mixedColumn_supported u t z w x i _
        (Fin.succ_ne_zero _) hi) (hColumn q) h
  obtain ⟨c,hc⟩ := exists_pathPhaseRotatedBlocks_detLaurent Prod.fst y 1 E F Z hLast hNear
  refine ⟨c,fun ε hε θ hθ ↦ ?_⟩
  have hB : Matrix.fromBlocks L 0 0 1*pathPhaseSplitMatrix (pathPhaseRotatedSampleMatrix W u t z y w ε x)*
      Matrix.fromBlocks R 0 0 1=pathPhaseRotatedBlocks Prod.fst y 1 E F Z ε :=
    pathPhaseRotatedSampleMatrix_eq_blocks u t hu ht z y w ε x
  have hDet := congrArg (fun A : Matrix (PathPhaseSplitSite W n) (PathPhaseSplitSite W n) ℂ ↦ ‖A.det‖^4) hB
  simp only [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,det_pathPhaseSplitMatrix,
    norm_mul,hc ε hε θ hθ] at hDet
  rw [← hDet]
  simp only [mul_pow,D]
  field_simp [(norm_pos_iff.mpr hL).ne',(norm_pos_iff.mpr hR).ne']

end NHBandPoisson
