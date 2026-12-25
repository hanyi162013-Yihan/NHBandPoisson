module

public import NHBandPoisson.CrossoverConeFrobeniusGramDrift
public import NHBandPoisson.CrossoverConeFactorDriftComparison

/-! A square-integrable Cholesky displacement has an integrable Gram
displacement. Its first moment is controlled by the Gram mean and its
own second moment. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_crossoverConeFrobeniusGramDisplacement_of_memLp {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → M[k]) (hA : Measurable A)
    (hD : MemLp (fun q ↦ crossoverConeFrobeniusCoordinates k (A q-1)) 2 μ) :
    Integrable (fun q ↦ crossoverConeFrobeniusGramDisplacement (A q)) μ := by
  let D (q : Ω) := A q-1
  let L := crossoverConeFrobeniusCoordinates k
  have hL := hD.norm
  change MemLp (fun q ↦ ‖L (D q)‖) 2 μ at hL
  simp only [L.norm_map] at hL
  have hI := hL.integrable (by norm_num)
  have hI₂ : Integrable (fun q ↦ ‖D q‖^2) μ := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hL.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hZ : Integrable (fun q ↦ 2*‖D q‖+‖D q‖^2) μ := (hI.const_mul _).add hI₂
  refine hZ.mono'
    (((measurable_crossoverConeFrobeniusGramDisplacement k).comp hA).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
  change ‖L (A q*(A q)ᴴ-1)‖ ≤ _
  rw [L.norm_map]
  have hEq : A q*(A q)ᴴ-1 = D q+(D q)ᴴ+D q*(D q)ᴴ := by
    unfold D
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
    noncomm_ring
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (frobenius_norm_mul _ _) |>.trans_eq ?_)
  rw [frobenius_norm_conjTranspose]
  ring

set_option maxHeartbeats 2800000 in
theorem norm_integral_crossoverConeFactor_displacement_le_of_gram_mean {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → M[k]) (hA : Measurable A)
    (hL : ∀ᵐ p ∂μ, (A p).IsLowerTriangular)
    (hD : ∀ᵐ p ∂μ, ∀ i, star (A p i i)=A p i i)
    (hX : MemLp (fun q ↦ crossoverConeFrobeniusCoordinates k (A q-1)) 2 μ) :
    ‖∫ q, crossoverConeFrobeniusCoordinates k (A q-1) ∂μ‖ ≤
      ‖∫ q, crossoverConeFrobeniusGramDisplacement (A q) ∂μ‖ + ∫ q, ‖A q-1‖^2 ∂μ := by
  let F := crossoverConeFrobeniusCoordinates k
  let R (p : Ω) : Z[k] := (A p,1)
  have hR : Measurable R := hA.prodMk measurable_const
  have hRm : IsProbabilityMeasure (μ.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  let ν : ProbabilityMeasure Z[k] := ⟨μ.map R,hRm⟩
  have hT₁ : MeasurableSet {P : M[k] | P.IsLowerTriangular} := by
    change MeasurableSet {P : M[k] | ∀ i j, i<j → P i j = 0}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun
        (measurable_id.eval_matrix (i := i) (j := j)) measurable_const
  have hT₂ : MeasurableSet {P : M[k] | ∀ i, star (P i i) = P i i} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ ?_
    have h := (measurable_id : Measurable (id : M[k] → M[k])).eval_matrix (i := i) (j := i)
    exact measurableSet_eq_fun ((continuous_star.measurable (α := ℂ)).comp h) h
  have hL' : ∀ᵐ p ∂(ν : Measure Z[k]), p.1.IsLowerTriangular ∧ p.2.IsLowerTriangular := by
    apply (ae_map_iff hR.aemeasurable ((measurable_fst hT₁).inter (measurable_snd hT₁))).mpr
    exact hL.mono fun p hp ↦ ⟨hp,Matrix.blockTriangular_one⟩
  have hD' : ∀ᵐ p ∂(ν : Measure Z[k]), (∀ i, star (p.1 i i)=p.1 i i) ∧ (∀ i, star (p.2 i i)=p.2 i i) := by
    apply (ae_map_iff hR.aemeasurable ((measurable_fst hT₂).inter (measurable_snd hT₂))).mpr
    exact hD.mono fun p hp ↦ ⟨hp,fun i ↦ by simp only [R,Matrix.one_apply_eq,star_one]⟩
  let X (p : Z[k]) := F (p.1-1)
  let Y (p : Z[k]) := F (p.2-1)
  let G (p : Z[k]) := F (p.1*p.1ᴴ-p.2*p.2ᴴ)
  have hFm := measurable_crossoverConeFrobeniusCoordinates k
  have hXM : Measurable X := hFm.comp (by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_fst.eval_matrix.sub_const _)
  have hYM : Measurable Y := hFm.comp (by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_snd.eval_matrix.sub_const _)
  have hGM : Measurable G := hFm.comp (by
    apply Measurable.of_eval_matrix
    intro i j
    have hG := measurable_crossoverConeGramReadout k
    exact ((hG.comp measurable_fst).eval_matrix (i := i) (j := j)).sub
      ((hG.comp measurable_snd).eval_matrix (i := i) (j := j)))
  have hX' : MemLp X 2 (ν : Measure Z[k]) :=
    (memLp_map_measure_iff hXM.aestronglyMeasurable hR.aemeasurable).mpr hX
  have hY' : MemLp Y 2 (ν : Measure Z[k]) := by
    apply (memLp_map_measure_iff hYM.aestronglyMeasurable hR.aemeasurable).mpr
    have hEq : Y ∘ R = (fun _ ↦ (0:E[k])) := by
      funext q
      simp [Y,R,F]
    rw [hEq]
    exact memLp_const 0
  have hI := integrable_crossoverConeFrobeniusGramDisplacement_of_memLp μ A hA hX
  have hG' : Integrable G (ν : Measure Z[k]) := by
    apply (integrable_map_measure hGM.aestronglyMeasurable hR.aemeasurable).mpr
    have hEq : G ∘ R = (fun q ↦ crossoverConeFrobeniusGramDisplacement (A q)) := by
      funext q
      simp only [G,R,Function.comp_apply,Matrix.conjTranspose_one,Matrix.one_mul]
      rfl
    rw [hEq]
    exact hI
  have h := norm_integral_crossoverConeFactor_difference_le_of_gram_mean ν hL' hD' hX' hY' hG'
  have hN := measurable_norm_crossoverConeFrobenius k
  have hA₁ : Measurable (fun p : Z[k] ↦ p.1-1) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_fst.eval_matrix.sub_const _
  have hA₂ : Measurable (fun p : Z[k] ↦ p.2-1) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_snd.eval_matrix.sub_const _
  have hA₃ : Measurable (fun p : Z[k] ↦ p.1-p.2) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_fst.eval_matrix.sub measurable_snd.eval_matrix
  have hMap (g : Z[k] → ℝ) (hg : Measurable g) :
      (∫ p, g p ∂μ.map R) = ∫ p, g (R p) ∂μ :=
    integral_map hR.aemeasurable hg.aestronglyMeasurable
  have hXmap := integral_map (μ := μ) hR.aemeasurable (hFm.comp hA₃).aestronglyMeasurable
  have hGmap := integral_map (μ := μ) hR.aemeasurable hGM.aestronglyMeasurable
  change ‖∫ p, F (p.1-p.2) ∂μ.map R‖ ≤ ‖∫ p, G p ∂μ.map R‖ +
    (Real.sqrt (∫ p : Z[k], ‖p.1-1‖^2 ∂μ.map R)+Real.sqrt (∫ p : Z[k], ‖p.2-1‖^2 ∂μ.map R))*
      Real.sqrt (∫ p : Z[k], ‖p.1-p.2‖^2 ∂μ.map R) at h
  change (∫ p : Z[k], F (p.1-p.2) ∂μ.map R) = ∫ p, F ((R p).1-(R p).2) ∂μ at hXmap
  have hZ₁ : Measurable (fun p : Z[k] ↦ ‖p.1-1‖^2) := (hN.comp hA₁).pow_const 2
  have hZ₂ : Measurable (fun p : Z[k] ↦ ‖p.2-1‖^2) := (hN.comp hA₂).pow_const 2
  have hZ₃ : Measurable (fun p : Z[k] ↦ ‖p.1-p.2‖^2) := (hN.comp hA₃).pow_const 2
  rw [hXmap,hGmap,hMap _ hZ₁,hMap _ hZ₂,hMap _ hZ₃] at h
  simp only [R,G,F,Matrix.conjTranspose_one,Matrix.one_mul,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    integral_zero,Real.sqrt_zero,add_zero] at h
  have hSq := Real.sq_sqrt (integral_nonneg (μ := μ) fun q ↦ sq_nonneg ‖A q-1‖)
  rw [pow_two] at hSq
  rw [hSq] at h
  exact h

end NHBandPoisson
