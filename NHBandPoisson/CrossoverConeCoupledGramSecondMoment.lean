module

public import NHBandPoisson.CrossoverConeCoupledReadoutMoments

/-! The coupled readouts share the same linear Gram fluctuation.
The only errors are bounded by the quadratic remainders. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
local notation "F[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)

theorem measurable_crossoverConeFrobeniusCoordinates (k : ℕ) :
    Measurable (crossoverConeFrobeniusCoordinates k) := by
  have hB : @BorelSpace M[k]
      ((inferInstance : PseudoMetricSpace M[k]).toUniformSpace.toTopologicalSpace) inferInstance :=
    inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  have hO : @OpensMeasurableSpace M[k]
      ((inferInstance : PseudoMetricSpace M[k]).toUniformSpace.toTopologicalSpace) inferInstance :=
    ⟨hB.measurable_eq.ge⟩
  exact (crossoverConeFrobeniusCoordinates k).continuous.measurable

set_option maxHeartbeats 2400000 in
theorem exists_norm_crossoverConeCoupledEulerFactorReadout_gram_le (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (q : E[k+1] × E[k+1]),
      let p := crossoverConeCoupledEulerFactorReadout k r ht q
      let a := crossoverConeGramReadout p.1
      let b := crossoverConeGramReadout p.2
      let R := t*C*(1+‖q.1‖^2+‖q.2‖^2)
      (‖a-1‖ ≤ Real.sqrt t*‖q.1‖+R) ∧
      (‖b-1‖ ≤ Real.sqrt t*‖q.2‖+R) ∧
      ‖a-b‖ ≤ Real.sqrt t*‖q.1-q.2‖+R := by
  obtain ⟨A,hA,hBound⟩ := exists_norm_crossoverConeClippedEulerFactorReadout_gram_sub_tangent_le k hr
  let B : ℝ := (((k+1:ℕ):ℝ)/4)*‖(1:M[k+1])‖
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A+B+1,by positivity,?_⟩
  intro t ht q p a b R
  let U := crossoverConeEulerHermitianReadout k
  let s := Real.sqrt t
  let da := a-1-s • U q.1
  let db := b-1-s • U q.2
  have hA' : ‖da‖ ≤ t*(A*‖q.1‖^2) := by
    have hh := hBound (s • q.1)
    simp only [LinearIsometryEquiv.norm_map,map_smul] at hh
    change ‖da‖ ≤ A*‖s • q.1‖^2 at hh
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg t),mul_pow,show s^2=t from Real.sq_sqrt ht.le] at hh
    exact hh.trans_eq (by ring)
  have hB' : ‖db‖ ≤ t*(‖q.2‖^2/4+B) :=
    frobenius_norm_crossoverConeIsotropicEulerFactorReadout_gram_sub_tangent_le k ht q.2
  have hR : ‖da‖+‖db‖ ≤ R := by
    refine (add_le_add hA' hB').trans ?_
    unfold R
    rw [← mul_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    nlinarith only [hA,hB,mul_nonneg hA (sq_nonneg ‖q.2‖),mul_nonneg hB (sq_nonneg ‖q.1‖),
      mul_nonneg hB (sq_nonneg ‖q.2‖),sq_nonneg ‖q.1‖,sq_nonneg ‖q.2‖]
  have hU (w : E[k+1]) : ‖s • U w‖ = s*‖w‖ := by
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact congrArg (fun x : ℝ ↦ s*x) (frobenius_norm_crossoverConeEulerHermitianReadout k w)
  have hAa : a-1 = s • U q.1+da := by unfold da; abel
  have hBb : b-1 = s • U q.2+db := by unfold db; abel
  have hAb : a-b = s • U (q.1-q.2) + (da-db) := by
    rw [map_sub,smul_sub]
    unfold da db
    abel
  refine ⟨?_,?_,?_⟩
  · rw [hAa]
    exact (norm_add_le _ _).trans (by rw [hU]; linarith only [hR,norm_nonneg db])
  · rw [hBb]
    exact (norm_add_le _ _).trans (by rw [hU]; linarith only [hR,norm_nonneg da])
  · rw [hAb]
    exact (norm_add_le _ _).trans (by rw [hU]; linarith only [(norm_sub_le da db).trans hR])

theorem memLp_and_integral_crossoverConeCoupledEulerFactorReadout_gram_error_le (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t)
      (π : ProbabilityMeasure (E[k+1] × E[k+1]))
      (_hl : MemLp (Prod.fst : E[k+1] × E[k+1] → E[k+1]) 4 (π : Measure (E[k+1] × E[k+1])))
      (_hq : MemLp (Prod.snd : E[k+1] × E[k+1] → E[k+1]) 4 (π : Measure (E[k+1] × E[k+1]))),
      let Q := (π : Measure (E[k+1] × E[k+1]))
      let R := crossoverConeCoupledEulerFactorReadout k r ht
      let L := crossoverConeFrobeniusCoordinates (k+1)
      let D (q : E[k+1] × E[k+1]) := L (crossoverConeGramReadout (R q).1-crossoverConeGramReadout (R q).2)
      MemLp D 2 Q ∧ (∫ q, ‖D q‖^2 ∂Q) ≤ 2*t*(∫ q : E[k+1] × E[k+1], ‖q.1-q.2‖^2 ∂Q) +
        C*t^2*(1+(∫ q : E[k+1] × E[k+1], ‖q.1‖^4 ∂Q)+(∫ q : E[k+1] × E[k+1], ‖q.2‖^4 ∂Q)) := by
  obtain ⟨A,hA,hP⟩ := exists_norm_crossoverConeCoupledEulerFactorReadout_gram_le k hr
  refine ⟨6*A^2,by positivity,?_⟩
  intro t ht π hl hq Q R L D
  let Y (q : E[k+1] × E[k+1]) := 1+‖q.1‖^2+‖q.2‖^2
  have hRm := measurable_crossoverConeCoupledEulerFactorReadout k r ht
  have hDis : Measurable (fun p : Z[k+1] ↦ crossoverConeGramReadout p.1-crossoverConeGramReadout p.2) := by
    apply Measurable.of_eval_matrix
    intro i j
    have hG := measurable_crossoverConeGramReadout (k+1)
    exact ((hG.comp measurable_fst).eval_matrix (i := i) (j := j)).sub
      ((hG.comp measurable_snd).eval_matrix (i := i) (j := j))
  have hDm : AEStronglyMeasurable D Q :=
    ((measurable_crossoverConeFrobeniusCoordinates (k+1)).comp (hDis.comp hRm)).aestronglyMeasurable
  have hX : MemLp (fun q : E[k+1] × E[k+1] ↦ q.1-q.2) 2 Q :=
    (hl.sub hq).mono_exponent (by norm_num)
  obtain ⟨hY,hIntegral⟩ := memLp_and_integral_one_add_norm_sq_pair_le Q Prod.fst Prod.snd hl hq
  have hSq (q : E[k+1] × E[k+1]) : ‖D q‖ ≤ Real.sqrt t*‖q.1-q.2‖ + t*(A*Y q) := by
    unfold D
    rw [L.norm_map,← mul_assoc]
    exact (hP ht q).2.2
  obtain ⟨hLP,hV⟩ :=
    memLp_and_integral_norm_sq_le_of_scaled_bound Q (fun q : E[k+1] × E[k+1] ↦ q.1-q.2)
      (fun q ↦ A*Y q) D hX (hY.const_mul A) hDm ht.le hSq
  refine ⟨hLP,hV.trans ?_⟩
  simp_rw [mul_pow,integral_const_mul]
  have hT := mul_le_mul_of_nonneg_left hIntegral
    (show 0 ≤ 2*t^2*A^2 by positivity)
  rw [probReal_univ] at hT
  nlinarith only [hT]

end NHBandPoisson
