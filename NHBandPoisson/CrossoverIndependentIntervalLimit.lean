module

public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! A finite family of independent block-interval observations
converges jointly when its marginal distributions converge. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Topology ProbabilityTheory RealInnerProductSpace

namespace NHBandPoisson

theorem tendstoInDistribution_crossoverIndependentFamily
    {I E Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : I → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (X : ℕ → I → Ω → E) (hX : ∀ n i, Measurable (X n i))
    (hInd : ∀ n, iIndepFun (X n) μ)
    (hLim : ∀ i, TendstoInDistribution (fun n ↦ X n i) atTop (id : E → E) (fun _ ↦ μ) (ν i)) :
    TendstoInDistribution (fun n x ↦ toLp 2 (fun i ↦ X n i x)) atTop
      (fun z : I → E ↦ toLp 2 z) (fun _ ↦ μ) (Measure.pi ν) := by
  let H := PiLp 2 (fun _ : I ↦ E)
  let A (n : ℕ) (x : Ω) : H := toLp 2 (fun i ↦ X n i x)
  let Z (x : I → E) : H := toLp 2 x
  have hAm (n : ℕ) : Measurable (A n) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr (hX n))
  have hZm : Measurable Z := (PiLp.continuous_toLp 2 _).measurable
  apply TendstoInDistribution.of_inner hZm.aemeasurable (fun n ↦ (hAm n).aemeasurable)
  intro v
  let p (i : I) (x : E) := ⟪x,v i⟫
  let F (n : ℕ) (i : I) (x : Ω) := p i (X n i x)
  let G (i : I) (x : I → E) := p i (x i)
  have hp (i : I) : Continuous (p i) := continuous_id.inner continuous_const
  have hFm (n : ℕ) (i : I) : Measurable (F n i) := (hp i).measurable.comp (hX n i)
  have hGm (i : I) : Measurable (G i) := (hp i).measurable.comp (measurable_pi_apply i)
  have hFI (n : ℕ) : iIndepFun (F n) μ := (hInd n).comp p (fun i ↦ (hp i).measurable)
  have hGI : iIndepFun G (Measure.pi ν) :=
    iIndepFun_pi (μ:=ν) (X:=p) (fun i ↦ (hp i).measurable.aemeasurable)
  have hGP (i : I) : (Measure.pi ν).map (G i)=(ν i).map (p i) := by
    change (Measure.pi ν).map (p i ∘ (fun x : I → E ↦ x i))=_
    rw [← Measure.map_map (hp i).measurable (measurable_pi_apply i),(measurePreserving_eval ν i).map_eq]
  have hEq (n : ℕ) : (fun x ↦ ⟪A n x,v⟫) = fun x ↦ ∑ i, F n i x := by
    funext x
    exact PiLp.inner_apply (𝕜:=ℝ) (A n x) v
  have hZEq : (fun x ↦ ⟪Z x,v⟫) = fun x ↦ ∑ i, G i x := by
    funext x
    exact PiLp.inner_apply (𝕜:=ℝ) (Z x) v
  have hv : Continuous (fun x : H ↦ ⟪x,v⟫) := continuous_id.inner continuous_const
  apply TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (hv.measurable.comp (hAm n)).aemeasurable) (hv.measurable.comp hZm).aemeasurable
  intro t
  change Tendsto (fun n ↦ charFun (μ.map (fun x ↦ ⟪A n x,v⟫)) t) atTop
    (𝓝 (charFun ((Measure.pi ν).map (fun x ↦ ⟪Z x,v⟫)) t))
  have hChar (n : ℕ) : charFun (μ.map (fun x ↦ ⟪A n x,v⟫)) t =
      ∏ i, charFun (μ.map (F n i)) t := by
    rw [hEq,(hFI n).charFun_map_fun_sum_eq_prod (fun i ↦ (hFm n i).aemeasurable),Finset.prod_apply]
  have hCharZ : charFun ((Measure.pi ν).map (fun x ↦ ⟪Z x,v⟫)) t =
      ∏ i, charFun ((ν i).map (p i)) t := by
    rw [hZEq,hGI.charFun_map_fun_sum_eq_prod (fun i ↦ (hGm i).aemeasurable),Finset.prod_apply]
    simp only [hGP]
  simp_rw [hChar,hCharZ]
  apply tendsto_finsetProd
  intro i _
  simpa only [F,Function.comp_def,id_eq] using (((hLim i).continuous_comp (hp i)).tendsto_charFun t)

end NHBandPoisson
