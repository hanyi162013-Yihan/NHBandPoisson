module

public import NHBandPoisson.JointPhaseAngleFibreBound

/-! The explicit angle density is jointly measurable before averaging
over the reference block-mass profiles. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {n W : ℕ} {X : Type*} [MeasurableSpace X]

theorem measurable_pathProfileWindow_comp {u : X → Fin (n+1) → ℝ} (hu : Measurable u) (j : Fin (n+1)) :
    Measurable (fun x ↦ pathProfileWindow (u x) j) := by
  unfold pathProfileWindow
  exact Finset.measurable_sum _ (fun i _ ↦ (measurable_pi_apply i).comp hu)

theorem measurable_pathSqrtProfile_comp {u : X → Fin (n+1) → ℝ} (hu : Measurable u) (j : Fin (n+1)) :
    Measurable (fun x ↦ (Real.sqrt (u x j):ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply j).comp hu))

theorem measurable_pathPhaseProfileScale_comp {u t : X → Fin (n+1) → ℝ}
    (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun x ↦ pathPhaseProfileScale (u x) (t x)) := by
  unfold pathPhaseProfileScale
  exact Finset.measurable_sum _ (fun j _ ↦ ((measurable_pi_apply j).comp hu).mul (measurable_pathProfileWindow_comp ht j))

theorem measurable_pathPhaseProfileAmplitude_eval {u t : X → Fin (n+1) → ℝ}
    (hu : Measurable u) (ht : Measurable t) (j : Fin (n+1)) :
    Measurable (fun x ↦ pathPhaseProfileAmplitude (u x) (t x) j) := by
  unfold pathPhaseProfileAmplitude
  exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    ((((measurable_pi_apply j).comp hu).mul ((measurable_pi_apply j).comp ht)).div
      (measurable_pathPhaseProfileScale_comp hu ht)))

theorem measurable_pathPhaseAngleInverseMark_comp (W : ℕ) {u t : X → Fin (n+1) → ℝ}
    {w : X → Fin (n+1) → ℂ} (hu : Measurable u) (ht : Measurable t) (hw : Measurable w) :
    Measurable (fun x ↦ pathPhaseAngleInverseMark W (u x) (t x) (w x)) := by
  unfold pathPhaseAngleInverseMark
  exact (((Finset.measurable_sum _ (fun j _ ↦ (measurable_pathPhaseProfileAmplitude_eval hu ht j).mul
    ((measurable_pi_apply j).comp hw))).norm.pow_const 2).const_mul _).const_mul _

theorem measurable_pathNormalizedAmplitudeEdge_comp {u t : X → Fin (n+1) → ℝ}
    (hu : Measurable u) (ht : Measurable t) (e : Fin n) :
    Measurable (fun x ↦ pathNormalizedAmplitudeEdge (u x) (t x) e) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [pathNormalizedAmplitudeEdge,Matrix.of_apply,pathAmplitudeEntryScale,pathAmplitudeEdgeNormSq]
  have hU (j : Fin (n+1)) := (measurable_pi_apply j).comp hu
  have hT (j : Fin (n+1)) := (measurable_pi_apply j).comp ht
  have h := ((hU e.castSucc).mul (hT e.succ)).inv.add (((hU e.succ).mul (hT e.castSucc)).inv)
  exact measurable_const.div ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp h)).mul
    ((measurable_pathSqrtProfile_comp hu i).mul (measurable_pathSqrtProfile_comp ht j)))

theorem measurable_pathAmplitudeExpansion_comp {u t : X → Fin (n+1) → ℝ} {y : X → Fin n → ℂ}
    (hu : Measurable u) (ht : Measurable t) (hy : Measurable y) :
    Measurable (fun x ↦ pathAmplitudeExpansion (u x) (t x) (y x)) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [pathAmplitudeExpansion,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.measurable_sum _ (fun e _ ↦ ((measurable_pi_apply e).comp hy).mul
    (measurable_pathNormalizedAmplitudeEdge_comp hu ht e).eval_matrix)

theorem measurable_pathPhaseMixedEnergy_comp {u t : X → Fin (n+1) → ℝ} {z : X → ℂ} {w : X → Fin (n+1) → ℂ}
    (hu : Measurable u) (ht : Measurable t) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun x ↦ pathPhaseMixedEnergy (u x) (t x) (z x) (w x)) := by
  unfold pathPhaseMixedEnergy
  apply (hz.norm.pow_const 2).mul
  apply Finset.measurable_sum
  intro j _
  exact ((((measurable_pi_apply j).comp hw).norm.pow_const 2).const_sub _).mul
    ((((measurable_pi_apply j).comp hu).div (measurable_pathProfileWindow_comp hu j)).add
      (((measurable_pi_apply j).comp ht).div (measurable_pathProfileWindow_comp ht j)))

theorem measurable_pathPhaseProjectNoise_comp {u t : X → Fin (n+1) → ℝ} {H : X → PathPhaseMatrix W n}
    (hu : Measurable u) (ht : Measurable t) (hH : Measurable H) :
    Measurable (fun x ↦ pathPhaseProjectNoise (u x) (t x) (H x)) := by
  apply Measurable.of_eval_matrix
  intro p q
  have hc : Measurable (fun x ↦ pathPhaseNoiseColumnCorrection (u x) (H x) p q) := by
    unfold pathPhaseNoiseColumnCorrection
    exact ((measurable_pathSqrtProfile_comp hu p.1).div (Complex.continuous_ofReal.measurable.comp
      (measurable_pathProfileWindow_comp hu q.1))).mul (Finset.measurable_sum _ (fun i _ ↦
        (measurable_pathSqrtProfile_comp hu i).mul hH.eval_matrix))
  have hr : Measurable (fun x ↦ pathPhaseNoiseRowCorrection (t x) (H x) p q) := by
    unfold pathPhaseNoiseRowCorrection
    exact ((measurable_pathSqrtProfile_comp ht q.1).div (Complex.continuous_ofReal.measurable.comp
      (measurable_pathProfileWindow_comp ht p.1))).mul (Finset.measurable_sum _ (fun i _ ↦
        (measurable_pathSqrtProfile_comp ht i).mul hH.eval_matrix))
  by_cases ha : OpenAdjacent p.1 q.1 <;> by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
    simp only [pathPhaseProjectNoise,Matrix.of_apply,ha,hp,hq,ite_true,ite_false]
  all_goals first | exact measurable_const | exact hH.eval_matrix.sub hc | exact hH.eval_matrix.sub hr |
    exact hH.eval_matrix

private theorem measurable_pathPhaseProjectedCornerVector_eval {u : X → Fin (n+1) → ℝ}
    (hu : Measurable u) (j : Fin (n+1)) (p : PathPhaseSite W n) :
    Measurable (fun x ↦ pathPhaseProjectedCornerVector W (u x) j p) := by
  unfold pathPhaseProjectedCornerVector pathPhaseLiftVector
  by_cases hp : p.2=0
  · simp only [ite_eq_left hp,pathAngleProjectedMatrix,Matrix.sub_apply]
    apply measurable_const.sub
    unfold pathAngleNormalMatrix
    by_cases h : OpenAdjacent p.1 j
    · simp only [Matrix.of_apply,ite_eq_left h,pathAngleNormalCoefficient]
      exact (measurable_pathSqrtProfile_comp hu p.1).mul
        (((measurable_pathSqrtProfile_comp hu j).mul measurable_const).div
          (Complex.continuous_ofReal.measurable.comp (measurable_pathProfileWindow_comp hu j)))
    · simp only [Matrix.of_apply,ite_eq_right h]
      exact measurable_const
  · simp only [ite_eq_right hp]
    exact measurable_const

theorem measurable_pathPhaseTransverseMean_comp {u t : X → Fin (n+1) → ℝ} {w : X → Fin (n+1) → ℂ}
    (hu : Measurable u) (ht : Measurable t) (hw : Measurable w) :
    Measurable (fun x ↦ pathPhaseTransverseMean W (u x) (t x) (w x)) := by
  apply Measurable.of_eval_matrix
  intro p q
  simp only [pathPhaseTransverseMean,Matrix.add_apply,Matrix.sum_apply]
  apply Measurable.const_add
  apply Finset.measurable_sum
  intro j _
  simp only [pathPhaseVertexMean,pathPhaseVertexColumn,pathPhaseVertexRow,pathPhaseVertexDiagonal,
    Matrix.vecMulVec_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hW := (measurable_pi_apply j).comp hw
  have hA := Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    ((hW.norm.pow_const 2).const_sub 1))
  exact ((hA.mul ((measurable_pathPhaseProjectedCornerVector_eval hu j p).mul_const _)).add
    (hA.mul ((measurable_pathPhaseProjectedCornerVector_eval ht j q).const_mul _))).sub
      ((Complex.continuous_conj.measurable.comp hW).mul_const _)

theorem measurable_pathPhaseDetWeight_comp (σ : ℝ≥0) {u t : X → Fin (n+1) → ℝ} {z : X → ℂ}
    {A : X → Matrix (Fin (n+1)) (Fin (n+1)) ℂ} {w : X → Fin (n+1) → ℂ}
    (hu : Measurable u) (ht : Measurable t) (hz : Measurable z) (hA : Measurable A) (hw : Measurable w) :
    Measurable (fun x ↦ ENNReal.ofReal (pathPhaseDetWeight W σ (u x) (t x) (z x) (A x) (w x))) := by
  let Y := X × PathPhaseNoiseSample W n
  let B (p : Y) := pathPhaseLiftMatrix W (A p.1)+(-z p.1) • pathPhaseTransverseMean W (u p.1) (t p.1) (w p.1)+
    pathPhaseProjectNoise (u p.1) (t p.1) (pathPhaseNoiseMatrix p.2)
  have hfst : Measurable (Prod.fst : Y → X) := measurable_fst
  have hT := measurable_pathPhaseTransverseMean_comp (W:=W) (hu.comp hfst)
    (ht.comp hfst) (hw.comp hfst)
  have hN := measurable_pathPhaseProjectNoise_comp (hu.comp hfst) (ht.comp hfst)
    (continuous_pathPhaseNoiseMatrix.measurable.comp measurable_snd)
  have hL : Measurable (fun p : Y ↦ pathPhaseLiftMatrix W (A p.1)) :=
    continuous_pathPhaseLiftMatrix.measurable.comp (hA.comp measurable_fst)
  have hB : Measurable B := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact (hL.eval_matrix.add (((hz.comp measurable_fst).neg).mul hT.eval_matrix)).add hN.eval_matrix
  let F (p : Y) := ENNReal.ofReal (‖(B p).det‖^4)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((continuous_id.matrix_det.norm.pow 4).measurable.comp hB)
  have h (x : X) : ENNReal.ofReal (pathPhaseDetWeight W σ (u x) (t x) (z x) (A x) (w x))=
      ∫⁻ g,F (x,g) ∂pathPhaseNoiseLaw W n σ :=
    ofReal_integral_eq_lintegral_ofReal
      (integrable_det_pow_pathPhaseProjectNoise σ (u x) (t x)
        (pathPhaseLiftMatrix W (A x)+(-z x) • pathPhaseTransverseMean W (u x) (t x) (w x)) 4)
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
  simp_rw [h]
  exact hF.lintegral_prod_right'

set_option maxHeartbeats 1600000 in
theorem measurable_pathPhaseAngleFibre_comp (W : ℕ) {u t : X → Fin (n+1) → ℝ} {z : X → ℂ}
    {w : X → Fin (n+1) → ℂ} (hu : Measurable u) (ht : Measurable t) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun x ↦ pathPhaseAngleFibre W (u x) (t x) (z x) (w x)) := by
  let Y := X × (Fin n → ℂ)
  let B (p : Y) := pathAmplitudeExpansion (u p.1) (t p.1) p.2
  let A (p : Y) := Matrix.vecMulVec (pathPhaseAlignedAmplitude (u p.1)) (pathPhaseAlignedAmplitude (t p.1))+B p
  let D (p : Y) := B p+z p.1 • Matrix.diagonal (w p.1)
  have hB : Measurable B := measurable_pathAmplitudeExpansion_comp (hu.comp measurable_fst)
    (ht.comp measurable_fst) measurable_snd
  have hA : Measurable A := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [A,Matrix.add_apply,Matrix.vecMulVec_apply,pathPhaseAlignedAmplitude]
    exact (((measurable_pathSqrtProfile_comp hu i).mul (measurable_pathSqrtProfile_comp ht j)).comp measurable_fst).add
      hB.eval_matrix
  have hD : Measurable D := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [D,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact hB.eval_matrix.add ((hz.comp measurable_fst).mul ((measurable_pi_apply i).comp (hw.comp measurable_fst)))
    · simp only [Matrix.diagonal_apply_ne _ h,mul_zero,add_zero]
      exact hB.eval_matrix
  let E (p : Y) := ‖D p‖^2+pathPhaseMixedEnergy (u p.1) (t p.1) (z p.1) (w p.1)
  have hD₂ : Measurable (fun p : Y ↦ ‖D p‖^2) := by
    simp only [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass]
    exact Finset.measurable_sum _ (fun j _ ↦ Finset.measurable_sum _ (fun i _ ↦ hD.eval_matrix.norm.pow_const 2))
  have hE : Measurable E := hD₂.add ((measurable_pathPhaseMixedEnergy_comp hu ht hz hw).comp measurable_fst)
  let F (p : Y) := ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*E p))*
    ENNReal.ofReal (pathPhaseDetWeight W (pathPhaseEntryVariance W) (u p.1) (t p.1) (z p.1) (A p) (w p.1))
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hE.const_mul _))).mul
    (measurable_pathPhaseDetWeight_comp (pathPhaseEntryVariance W) (hu.comp measurable_fst) (ht.comp measurable_fst)
      (hz.comp measurable_fst) hA (hw.comp measurable_fst))
  exact hF.lintegral_prod_right'

end NHBandPoisson
