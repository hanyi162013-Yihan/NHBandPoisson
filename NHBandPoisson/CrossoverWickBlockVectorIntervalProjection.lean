module

public import NHBandPoisson.CrossoverWickBlockJointVectorCLT
public import NHBandPoisson.CrossoverWickBlockIntervalProjection

/-! Independent interval blocks give the joint limit of the Wick
score and all labeled Gaussian partial sums on a finite grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "E[" J "]" => EuclideanSpace ℝ (Option J)

def crossoverWickVectorIntervalProjection {I J D : Type*} [Fintype I]
    (w : I → ℝ) (A : D → I → ℝ) (x : I → E[J]) : ℝ × (D → J → ℝ) :=
  (∑ i, w i*x i none, fun d j ↦ ∑ i, A d i*w i*x i (.some j))

theorem continuous_crossoverWickVectorIntervalProjection {I J D : Type*} [Fintype I] [Fintype J]
    (A : D → I → ℝ) :
    Continuous (fun x : (I → ℝ) × (I → E[J]) ↦ crossoverWickVectorIntervalProjection x.1 A x.2) := by
  have hC (i : I) (r : Option J) : Continuous (fun x : (I → ℝ) × (I → E[J]) ↦ x.2 i r) :=
    (PiLp.continuous_apply 2 _ r).comp ((continuous_apply i).comp continuous_snd)
  unfold crossoverWickVectorIntervalProjection
  apply Continuous.prodMk
  · exact continuous_finsetSum _ fun i _ ↦ (((continuous_apply i).comp continuous_fst).mul (hC i none))
  · apply continuous_pi
    intro d
    apply continuous_pi
    intro j
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_const.mul ((continuous_apply i).comp continuous_fst)).mul (hC i (.some j)))

set_option maxHeartbeats 4200000 in
theorem tendstoInDistribution_crossoverWickBlockVectorIntervalProjection
    {I J D : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype D]
    {K : Type*} {d : ℕ} (hd : 0<d)
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (v : J → Fin d → ℝ)
    (hO : ∀ a b, a ≠ b → (∑ j, v a j * v b j) = 0)
    (b m : ℕ → I → ℕ)
    (hDisj : ∀ n, Function.Injective (fun p : (i : I) × Fin (m n i) ↦ b n p.1+p.2.val))
    (hm : ∀ i, Tendsto (fun n ↦ m n i) atTop atTop)
    (w : ℕ → I → ℝ) (w₀ : I → ℝ) (hw : Tendsto w atTop (𝓝 w₀)) (A : D → I → ℝ) :
    let ν := multivariateGaussian (0 : E[J]) (crossoverWickBlockJointVectorCovariance B u c v)
    let F (n : ℕ) (x : ℕ → ℝ) :=
      crossoverWickVectorIntervalProjection (w n) A (fun i ↦
        crossoverGaussianBlockIntervalSum (crossoverWickBlockJointVectorScore B u c v) (b n i) (m n i) x)
    TendstoInDistribution F atTop (crossoverWickVectorIntervalProjection w₀ A)
      (fun _ ↦ crossoverInfiniteInnovationLaw) (Measure.pi fun _ : I ↦ ν) := by
  intro ν F
  let Z := WithLp 2 (I → E[J])
  let f := crossoverWickBlockJointVectorScore B u c v
  have hf : Measurable f := measurable_crossoverWickBlockJointVectorScore B u c v
  let U (n : ℕ) (x : ℕ → ℝ) (i : I) := crossoverGaussianBlockIntervalSum f (b n i) (m n i) x
  have hU (n : ℕ) : Measurable (U n) := measurable_pi_iff.mpr fun i ↦
    measurable_crossoverGaussianBlockIntervalSum hd f hf (b n i) (m n i)
  let T (p : (I → ℝ) × Z) := crossoverWickVectorIntervalProjection p.1 A p.2.ofLp
  have hLp : Continuous (fun z : Z ↦ z.ofLp) := PiLp.continuous_ofLp 2 _
  have hTo : Measurable (fun z : I → E[J] ↦ toLp 2 z) := (PiLp.continuous_toLp 2 _).measurable
  have hT : Continuous T := (continuous_crossoverWickVectorIntervalProjection A).comp
    (continuous_fst.prodMk (hLp.comp continuous_snd))
  have hTa (w : I → ℝ) : Continuous (fun z : Z ↦ T (w,z)) :=
    hT.comp (continuous_const.prodMk continuous_id)
  have hCLT := tendstoInDistribution_crossoverGaussianBlockIntervalsSum hd f hf ν
    (tendstoInDistribution_crossoverWickBlockJointVectorSum hd B u c v hO) b m hDisj hm
  have hPush := (continuous_probabilityMeasure_map_of_joint_continuous hT).continuousAt.tendsto.comp
    (hw.prodMk_nhds hCLT.tendsto)
  have hF (n : ℕ) : Measurable (F n) :=
    (hTa (w n)).measurable.comp (hTo.comp (hU n))
  have hF₀ : Measurable (crossoverWickVectorIntervalProjection w₀ A) :=
    (hTa w₀).measurable.comp hTo
  refine ⟨fun n ↦ (hF n).aemeasurable,hF₀.aemeasurable,?_⟩
  let Q : ProbabilityMeasure Z := ⟨(Measure.pi fun _ : I ↦ ν).map (fun z : I → E[J] ↦ toLp 2 z),
      (Measure.isProbabilityMeasure_map_iff hTo.aemeasurable).mpr inferInstance⟩
  have hLaw : Q.map (fun z ↦ T (w₀,z)) =
      ⟨(Measure.pi fun _ : I ↦ ν).map (crossoverWickVectorIntervalProjection w₀ A),
        (Measure.isProbabilityMeasure_map_iff hF₀.aemeasurable).mpr inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.coe_mk]
    exact Measure.map_map (hTa w₀).measurable hTo
  change Tendsto _ atTop (𝓝 (Q.map (fun z ↦ T (w₀,z)))) at hPush
  rw [hLaw] at hPush
  refine hPush.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply,ProbabilityMeasure.coe_mk]
  exact Measure.map_map (hTa (w n)).measurable (hTo.comp (hU n))

end NHBandPoisson
