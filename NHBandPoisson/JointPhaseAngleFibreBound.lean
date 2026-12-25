module

public import NHBandPoisson.JointPhaseBlockReference
public import NHBandPoisson.OpenJointAlignedDensity

/-! The overlap bound for the Gaussian fibre integrated over the actual
relative-angle measure at fixed masses. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal NNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseAngleFibre (W : ℕ) (u t : Fin (n+1) → ℝ) (z : ℂ) (w : Fin (n+1) → ℂ) : ℝ≥0∞ :=
  let A := Matrix.vecMulVec (pathPhaseAlignedAmplitude u) (pathPhaseAlignedAmplitude t)
  ∫⁻ y, ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*
      (‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2+pathPhaseMixedEnergy u t z w)))*
    ENNReal.ofReal (pathPhaseDetWeight W (pathPhaseEntryVariance W) u t z (A+pathAmplitudeExpansion u t y) w)

noncomputable def pathPhaseAngleInverseMark (W : ℕ) (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ) : ℝ :=
  3*((W+2:ℝ)*‖∑ j,pathPhaseProfileAmplitude u t j*w j‖^2)

theorem measurable_pathPhaseAngleInverseMark (W : ℕ) (u t : Fin (n+1) → ℝ) :
    Measurable (pathPhaseAngleInverseMark W u t) := by
  unfold pathPhaseAngleInverseMark
  exact (((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).const_mul _).norm.pow_const 2).const_mul _).const_mul _

set_option maxHeartbeats 2100000 in
theorem lintegral_pathPhaseAngleFibre_gibbs (W : ℕ) (u t : Fin (n+1) → ℝ) (hu : ∀ j,0<u j) (z : ℂ)
    (H : (Fin (n+1) → ℂ) → ℝ≥0∞) (hH : Measurable H) :
    let σ := pathPhaseEntryVariance W
    let κ := 1-2/(W+2:ℝ)
    (∫⁻ w,pathPhaseAngleFibre W u t z w*H w ∂pathPhaseAnglePi W n)=
      pathPhaseAngleGibbsConstant W u t z*
        ∫⁻ g,pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ) g * H (g ∘ pathPhaseVertexIndex) := by
  intro σ κ
  let A := Matrix.vecMulVec (pathPhaseAlignedAmplitude u) (pathPhaseAlignedAmplitude t)
  let v (g : Fin (2*n+1) → ℂ) := g ∘ pathPhaseVertexIndex
  let b (g : Fin (2*n+1) → ℂ) := g ∘ pathPhaseEdgeIndex
  let e := pathPhaseSeparatedAngles n
  let E (g : Fin (2*n+1) → ℂ) :=
    ‖pathAmplitudeExpansion u t (b g)+z • Matrix.diagonal (v g)‖^2+pathPhaseMixedEnergy u t z (v g)
  let f (g : Fin (2*n+1) → ℂ) := ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*E g))*
    ENNReal.ofReal (pathPhaseAlignedDetPrefactor W σ u t z g)
  have hV : Continuous v := continuous_pi (fun j ↦ continuous_apply (pathPhaseVertexIndex j))
  have hB : Continuous b := continuous_pi (fun j ↦ continuous_apply (pathPhaseEdgeIndex j))
  have hA : Continuous (fun y : Fin n → ℂ ↦ pathAmplitudeExpansion u t y) := by
    apply continuous_matrix
    intro i j
    simp only [pathAmplitudeExpansion,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact continuous_finsetSum _ (fun k _ ↦ (continuous_apply k).mul continuous_const)
  have hD : Continuous (fun g : Fin (2*n+1) → ℂ ↦ z • Matrix.diagonal (v g)) := by
    apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.smul_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
      exact continuous_const.mul ((continuous_apply i).comp hV)
    · simp only [Matrix.smul_apply,Matrix.diagonal_apply_ne _ h,smul_zero]
      exact continuous_const
  have hM : Continuous (fun g : Fin (2*n+1) → ℂ ↦ pathPhaseMixedEnergy u t z (v g)) := by
    unfold pathPhaseMixedEnergy
    apply continuous_const.mul
    exact continuous_finsetSum _ (fun i _ ↦
      (continuous_const.sub (((continuous_apply i).comp hV).norm.pow 2)).mul continuous_const)
  have hE : Measurable E := (((hA.comp hB).add hD).norm.pow 2 |>.add hM).measurable
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hE.const_mul _))).mul
    (ENNReal.measurable_ofReal.comp (measurable_pathPhaseInterleavedDetWeight W σ u t z A))
  have hSep (w : Fin (n+1) → ℂ) (y : Fin n → ℂ) :
      v (e.symm (w,y))=w ∧ b (e.symm (w,y))=y := by
    have h := pathPhaseSeparatedAngles_apply (e.symm (w,y))
    change e (e.symm (w,y))=(v (e.symm (w,y)),b (e.symm (w,y))) at h
    rw [MeasurableEquiv.apply_symm_apply] at h
    exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  have hSlice (w : Fin (n+1) → ℂ) :
      pathPhaseAngleFibre W u t z w*H w=∫⁻ y,f (e.symm (w,y))*H (v (e.symm (w,y))) := by
    have h (y : Fin n → ℂ) :
        f (e.symm (w,y))=ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*
          (‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2+pathPhaseMixedEnergy u t z w)))*
            ENNReal.ofReal (pathPhaseDetWeight W σ u t z (A+pathAmplitudeExpansion u t y) w) := by
      unfold f E pathPhaseAlignedDetPrefactor pathPhaseInterleavedDetWeight
      change ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*
        (‖pathAmplitudeExpansion u t (b (e.symm (w,y)))+z • Matrix.diagonal (v (e.symm (w,y)))‖^2+
          pathPhaseMixedEnergy u t z (v (e.symm (w,y))))))*ENNReal.ofReal
        (pathPhaseDetWeight W σ u t z (A+pathAmplitudeExpansion u t (b (e.symm (w,y)))) (v (e.symm (w,y))))=_
      rw [(hSep w y).1,(hSep w y).2]
    have hm : Measurable (fun y : Fin n → ℂ ↦ f (e.symm (w,y))) :=
      hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
    simp_rw [fun y ↦ (hSep w y).1]
    rw [lintegral_mul_const _ hm,lintegral_congr h]
    rfl
  simp_rw [hSlice]
  have hm : Measurable (fun g : Fin (2*n+1) → ℂ ↦ f g*H (v g)) := hf.mul (hH.comp hV.measurable)
  unfold pathPhaseAnglePi
  rw [lintegral_pathPhaseAngles_amplitudes W hm]
  have h (g : Fin (2*n+1) → ℂ) :
      (∏ j,kernelSphereFirstDensity W (v g j))*(f g*H (v g))=
        pathPhaseAngleGibbsConstant W u t z*(pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ) g*H (v g)) := by
    have hG := pathPhaseAngleGaussianDensity_eq_gibbs W σ u t hu z g
    dsimp only at hG
    rw [mul_assoc] at hG
    change (∏ j,kernelSphereFirstDensity W (v g j))*f g=
      pathPhaseAngleGibbsConstant W u t z*pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ) g at hG
    rw [← mul_assoc,hG,mul_assoc]
  change (∫⁻ g,(∏ j,kernelSphereFirstDensity W (v g j))*(f g*H (v g)))=_
  rw [lintegral_congr h]
  have hG : Measurable (fun g ↦ pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ) g*H (v g)) :=
    (measurable_pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ)).mul (hH.comp hV.measurable)
  exact lintegral_const_mul _ hG

theorem exists_lintegral_pathPhaseAngleFibre_inverseMark_sq_le {δ C : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hC : 0≤C) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧
    ∀ n W : ℕ, 4/δ≤(W+2:ℝ) →
      ∀ (u t : Fin (n+1) → ℝ), (∀ j,0<u j) → (∀ j,0<t j) →
      ∀ z : ℂ, ‖z‖≤1 →
      (∀ e : Fin n,t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C) →
      (∀ j,3*‖z‖^2*t j/pathProfileWindow t j≤1-δ) →
      (∫⁻ w,pathPhaseAngleFibre W u t z w*ENNReal.ofReal ((pathPhaseAngleInverseMark W u t w)^2)
          ∂pathPhaseAnglePi W n)≤
        K*∫⁻ w,pathPhaseAngleFibre W u t z w ∂pathPhaseAnglePi W n := by
  obtain ⟨K,hK,h⟩ := exists_lintegral_alignedGibbs_physicalOverlap_le hδ hδ' hC
  refine ⟨9*K,ENNReal.mul_ne_top (by finiteness) hK,?_⟩
  intro n W hW u t hu ht z hz hR hm
  let σ := pathPhaseEntryVariance W
  let κ := 1-2/(W+2:ℝ)
  let F := pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ)
  let B := pathPhaseAngleGibbsConstant W u t z
  let O (g : Fin (2*n+1) → ℂ) := pathPhaseOverlap (W+2:ℝ) (pathPhaseProfileAmplitude u t) g
  have hF : Measurable F := measurable_pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ)
  have hO : Measurable (fun g ↦ ENNReal.ofReal ((O g)^2)) :=
    ENNReal.measurable_ofReal.comp (((continuous_pathPhaseOverlap _ _).pow 2).measurable)
  have hB := h n W hW u t hu ht z hz hR hm σ
  have hm' : Measurable (fun w ↦ ENNReal.ofReal ((pathPhaseAngleInverseMark W u t w)^2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_pathPhaseAngleInverseMark W u t).pow_const 2)
  rw [lintegral_pathPhaseAngleFibre_gibbs W u t hu z _ hm']
  have hOne := lintegral_pathPhaseAngleFibre_gibbs W u t hu z (fun _ ↦ 1) measurable_const
  simp only [mul_one] at hOne
  rw [hOne]
  have hEq (g : Fin (2*n+1) → ℂ) :
      F g*ENNReal.ofReal ((pathPhaseAngleInverseMark W u t (g ∘ pathPhaseVertexIndex))^2)=
        9*(F g*ENNReal.ofReal ((O g)^2)) := by
    change F g*ENNReal.ofReal ((3*O g)^2)=_
    rw [mul_pow,ENNReal.ofReal_mul (by positivity : 0≤(3:ℝ)^2)]
    norm_num
    ac_rfl
  change B*(∫⁻ g,F g*ENNReal.ofReal ((pathPhaseAngleInverseMark W u t (g ∘ pathPhaseVertexIndex))^2))≤_
  have hM : Measurable (fun g ↦ F g*ENNReal.ofReal ((O g)^2)) := hF.mul hO
  rw [lintegral_congr hEq,lintegral_const_mul _ hM]
  calc
    _≤B*(9*(K*∫⁻ g,F g)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB zero_le) zero_le
    _=_ := by change _=9*K*(B*∫⁻ g,F g); ac_rfl

end NHBandPoisson
