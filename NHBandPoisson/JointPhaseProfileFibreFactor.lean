module

public import NHBandPoisson.OpenJointMarkedFibre

/-! Measurability of the profile factor in the marked angle law. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 1800000 in
theorem measurable_pathPhaseProfileFibreFactor_comp (W : ℕ) {u t : X → Fin (n+1) → ℝ}
    (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun x ↦ pathPhaseProfileFibreFactor W (u x) (t x)) := by
  let hW : 0<W+2 := by omega
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
  let S := openJointScalarSupport hW (Nat.succ_pos n)
  let N := OpenJointScalarCount (W+2) (n+1)
  let L (x : X) := pathPhaseLiftVector W (pathPhaseAlignedAmplitude (u x)) ∘ e
  let R (x : X) := pathPhaseLiftVector W (pathPhaseAlignedAmplitude (t x)) ∘ e
  let T (x : X) := pathPhaseAmplitudeBasis (u x) (t x)
  let d := ENNReal.ofReal ((2*Real.pi*(pathPhaseEntryVariance W:ℝ))^n)
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : (e i).2=0
    · simpa only [L,Function.comp_apply,pathPhaseLiftVector,ite_eq_left h,pathPhaseAlignedAmplitude] using
        measurable_pathSqrtProfile_comp hu (e i).1
    · simpa only [L,Function.comp_apply,pathPhaseLiftVector,ite_eq_right h] using measurable_const (a:=(0:ℂ))
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : (e i).2=0
    · simpa only [R,Function.comp_apply,pathPhaseLiftVector,ite_eq_left h,pathPhaseAlignedAmplitude] using
        measurable_pathSqrtProfile_comp ht (e i).1
    · simpa only [R,Function.comp_apply,pathPhaseLiftVector,ite_eq_right h] using measurable_const (a:=(0:ℂ))
  have hLR : Measurable (fun x : X ↦ (L x,R x)) := hL.prodMk hR
  have hD : Measurable (fun x ↦ jointNormalizedConstraintVolume S (L x) (R x)) := by
    change Measurable ((fun p : JointLinePair N ↦ jointNormalizedConstraintVolume S p.1 p.2) ∘
      (fun x : X ↦ (L x,R x)))
    exact (continuous_jointNormalizedConstraintVolume S).measurable.comp hLR
  have hT : Measurable T := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (measurable_pathNormalizedAmplitudeEdge_comp hu ht j).eval_matrix
  have hG : Measurable (fun x ↦ (T x)ᴴ*T x) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
    exact Finset.measurable_sum _ (fun k _ ↦ (Complex.continuous_conj.measurable.comp hT.eval_matrix).mul hT.eval_matrix)
  have hG' : Measurable (fun x ↦ ((T x)ᴴ*T x).det.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_det).measurable.comp hG
  change Measurable (fun x ↦ ENNReal.ofReal (pathPhaseProfileScale (u x) (t x)/
      (3*(W+2:ℝ)*jointNormalizedConstraintVolume S (L x) (R x)))*
    (d⁻¹*ENNReal.ofReal ((T x)ᴴ*T x).det.re))
  exact (ENNReal.measurable_ofReal.comp ((measurable_pathPhaseProfileScale_comp hu ht).div
    (hD.const_mul _))).mul ((ENNReal.measurable_ofReal.comp hG').const_mul _)

end NHBandPoisson
