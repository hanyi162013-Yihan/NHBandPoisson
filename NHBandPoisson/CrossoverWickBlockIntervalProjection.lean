module

public import NHBandPoisson.CrossoverGaussianBlockIntervals
public import NHBandPoisson.CrossoverWickBlockJointCLT
public import NHBandPoisson.ParameterizedProbabilityMeasureTransform

/-! A jointly converging family of cubic and linear interval scores
can be combined into a single cubic score and several linear readouts.
The limiting cubic score is independent of all linear readouts. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp Set
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem indepFun_crossoverWickIntervalLimit_coordinates {I : Type*} [Fintype I]
    {K : Type*} {d : ℕ} (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (v : Fin d → ℝ) :
    IndepFun (fun (x : I → E) i ↦ x i 0) (fun x i ↦ x i 1)
      (Measure.pi fun _ : I ↦ multivariateGaussian 0 (crossoverWickBlockJointCovariance B u c v)) := by
  let ν := multivariateGaussian (0:E) (crossoverWickBlockJointCovariance B u c v)
  let μ := Measure.pi (fun _ : I ↦ ν)
  let f (i : I) (j : Fin 2) (x : I → E) := x i j
  have hEval (j : Fin 2) : Measurable (fun a : E ↦ a j) := (PiLp.continuous_apply 2 _ j).measurable
  have hf (i : I) (j : Fin 2) : Measurable (f i j) := (hEval j).comp (measurable_pi_apply i)
  have hI : iIndepFun (fun i (x : I → E) j ↦ f i j x) μ :=
    iIndepFun_pi (μ:=fun _ : I ↦ ν) (X:=fun _ ↦ fun x : E ↦ fun j : Fin 2 ↦ x j)
      (fun _ ↦ (measurable_pi_iff.mpr hEval).aemeasurable)
  have hLocal : iIndepFun (fun j (x : E) ↦ x j) ν :=
    iIndepFun_crossoverWickBlockJointLimit B u c v
  have hRow (i : I) : iIndepFun (f i) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hf i j).aemeasurable)).mpr
    have hMP : MeasurePreserving (fun x : I → E ↦ x i) μ ν :=
      measurePreserving_eval (fun _ : I ↦ ν) i
    have hVec : Measurable (fun a : E ↦ fun j : Fin 2 ↦ a j) := measurable_pi_iff.mpr hEval
    change μ.map ((fun a : E ↦ fun j : Fin 2 ↦ a j) ∘ (fun x ↦ x i)) =
      Measure.pi fun j : Fin 2 ↦ μ.map ((fun a : E ↦ a j) ∘ (fun x ↦ x i))
    rw [← Measure.map_map hVec hMP.measurable,hMP.map_eq,
      hLocal.map_fun_eq_pi_map (fun j ↦ (hEval j).aemeasurable)]
    congr 1
    funext j
    rw [← Measure.map_map (hEval j) hMP.measurable,hMP.map_eq]
  have hAll := iIndepFun_uncurry' hf hI hRow
  let S : Set (I×Fin 2) := {p | p.2=0}
  let T : Set (I×Fin 2) := {p | p.2=1}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun p hp hq ↦
    (by decide : (0:Fin 2)≠1) ((show p.2=0 from hp).symm.trans (show p.2=1 from hq))
  let A (g : S → ℝ) (i : I) := g ⟨(i,0),rfl⟩
  let D (g : T → ℝ) (i : I) := g ⟨(i,1),rfl⟩
  have hA : Measurable A := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hD : Measurable D := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact (hAll.indepFun_set S T hST (fun p ↦ hf p.1 p.2)).comp hA hD

def crossoverWickIntervalProjection {I J : Type*} [Fintype I]
    (w : I → ℝ) (A : J → I → ℝ) (x : I → E) : ℝ × (J → ℝ) :=
  (∑ i, w i*x i 0, fun j ↦ ∑ i, A j i*w i*x i 1)

theorem continuous_crossoverWickIntervalProjection {I J : Type*} [Fintype I]
    (A : J → I → ℝ) :
    Continuous (fun x : (I → ℝ)×(I → E) ↦ crossoverWickIntervalProjection x.1 A x.2) := by
  have hC (i : I) (r : Fin 2) : Continuous (fun x : (I → ℝ)×(I → E) ↦ x.2 i r) :=
    (PiLp.continuous_apply 2 _ r).comp ((continuous_apply i).comp continuous_snd)
  unfold crossoverWickIntervalProjection
  apply Continuous.prodMk
  · exact continuous_finsetSum _ fun i _ ↦ (((continuous_apply i).comp continuous_fst).mul (hC i 0))
  · apply continuous_pi
    intro j
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_const.mul ((continuous_apply i).comp continuous_fst)).mul (hC i 1))

theorem indepFun_crossoverWickIntervalLimit_projection {I J : Type*} [Fintype I]
    {K : Type*} {d : ℕ} (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (v : Fin d → ℝ)
    (w : I → ℝ) (A : J → I → ℝ) :
    IndepFun (fun x ↦ (crossoverWickIntervalProjection w A x).1)
      (fun x ↦ (crossoverWickIntervalProjection w A x).2)
      (Measure.pi fun _ : I ↦ multivariateGaussian 0 (crossoverWickBlockJointCovariance B u c v)) := by
  let f (x : I → ℝ) := ∑ i, w i*x i
  let g (x : I → ℝ) (j : J) := ∑ i, A j i*w i*x i
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ by unfold g; fun_prop
  exact (indepFun_crossoverWickIntervalLimit_coordinates B u c v).comp hf hg

set_option maxHeartbeats 1600000 in
theorem tendstoInDistribution_crossoverWickBlockIntervalProjection
    {I J : Type*} [Fintype I] [Fintype J] {K : Type*} {d : ℕ} (hd : 0<d)
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (v : Fin d → ℝ)
    (b m : ℕ → I → ℕ)
    (hDisj : ∀ n, Function.Injective (fun p : (i : I) × Fin (m n i) ↦ b n p.1+p.2.val))
    (hm : ∀ i, Tendsto (fun n ↦ m n i) atTop atTop)
    (w : ℕ → I → ℝ) (w₀ : I → ℝ) (hw : Tendsto w atTop (𝓝 w₀)) (A : J → I → ℝ) :
    let ν := multivariateGaussian (0:E) (crossoverWickBlockJointCovariance B u c v)
    let F (n : ℕ) (x : ℕ → ℝ) :=
      crossoverWickIntervalProjection (w n) A (fun i ↦
        crossoverGaussianBlockIntervalSum (crossoverWickBlockJointScore B u c v) (b n i) (m n i) x)
    TendstoInDistribution F atTop (crossoverWickIntervalProjection w₀ A)
      (fun _ ↦ crossoverInfiniteInnovationLaw) (Measure.pi fun _ : I ↦ ν) := by
  intro ν F
  let Z := WithLp 2 (I → E)
  let f := crossoverWickBlockJointScore B u c v
  have hf : Measurable f := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_crossoverWickBlockPolynomial B u c
    · exact measurable_crossoverGaussianLinearScore v
  let U (n : ℕ) (x : ℕ → ℝ) (i : I) := crossoverGaussianBlockIntervalSum f (b n i) (m n i) x
  have hU (n : ℕ) : Measurable (U n) := measurable_pi_iff.mpr fun i ↦
    measurable_crossoverGaussianBlockIntervalSum hd f hf (b n i) (m n i)
  let T (p : (I → ℝ) × Z) := crossoverWickIntervalProjection p.1 A p.2.ofLp
  have hLp : Continuous (fun z : Z ↦ z.ofLp) := PiLp.continuous_ofLp 2 _
  have hTo : Measurable (fun z : I → E ↦ toLp 2 z) := (PiLp.continuous_toLp 2 _).measurable
  have hT : Continuous T := (continuous_crossoverWickIntervalProjection A).comp
    (continuous_fst.prodMk (hLp.comp continuous_snd))
  have hTa (w : I → ℝ) : Continuous (fun z : Z ↦ T (w,z)) :=
    hT.comp (continuous_const.prodMk continuous_id)
  have hCLT := tendstoInDistribution_crossoverGaussianBlockIntervalsSum hd f hf ν
    (tendstoInDistribution_crossoverWickBlockJointSum hd B u c v) b m hDisj hm
  have hPush := (continuous_probabilityMeasure_map_of_joint_continuous hT).continuousAt.tendsto.comp
    (hw.prodMk_nhds hCLT.tendsto)
  have hF (n : ℕ) : Measurable (F n) :=
    (hTa (w n)).measurable.comp (hTo.comp (hU n))
  have hF₀ : Measurable (crossoverWickIntervalProjection w₀ A) :=
    (hTa w₀).measurable.comp hTo
  refine ⟨fun n ↦ (hF n).aemeasurable,hF₀.aemeasurable,?_⟩
  let Q : ProbabilityMeasure Z := ⟨(Measure.pi fun _ : I ↦ ν).map (fun z : I → E ↦ toLp 2 z),
      (Measure.isProbabilityMeasure_map_iff hTo.aemeasurable).mpr inferInstance⟩
  have hLaw : Q.map (fun z ↦ T (w₀,z)) =
      ⟨(Measure.pi fun _ : I ↦ ν).map (crossoverWickIntervalProjection w₀ A),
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
