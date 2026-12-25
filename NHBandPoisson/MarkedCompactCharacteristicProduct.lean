module

public import NHBandPoisson.CharacteristicCovarianceProductLimit
public import Mathlib.Topology.ContinuousMap.Compact

/-! Continuous tests of a compact observation paired with scalar
characters determine its joint law with a real mark. -/

@[expose] public noncomputable section

open Filter MeasureTheory Topology
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 18000000 in
theorem tendsto_probabilityMeasure_markedEmbedded_of_charCovariance
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)] {G E : Type*}
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E]
    (e : G→E) (he : Continuous e) (μ : ∀ n,ProbabilityMeasure (X n))
    (a : ∀ n,X n→ℝ) (u : ∀ n,X n→G) (ha : ∀ n,Measurable (a n)) (hu : ∀ n,Measurable (u n))
    (A : ProbabilityMeasure ℝ) (B : ProbabilityMeasure E)
    (hA : Tendsto (fun n ↦ (μ n).map (a n)) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ (μ n).map (e ∘ u n)) atTop (𝓝 B))
    (hCov : ∀ (ξ : ℝ) (g : C(G,ℂ)),
      let c n (x : X n) := Complex.exp (Complex.I*(↑(ξ*a n x):ℂ))
      Tendsto (fun n ↦ (∫ x,c n x*g (u n x) ∂(μ n:Measure (X n)))-
        (∫ x,c n x ∂(μ n:Measure (X n)))*(∫ x,g (u n x) ∂(μ n:Measure (X n)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (a n x,e (u n x)))) atTop (𝓝 (A.prod B)) := by
  let b n := e ∘ u n
  have hb (n : ℕ) : Measurable (b n) := he.measurable.comp (hu n)
  let F n (x : X n) := (a n x,b n x)
  have hF (n : ℕ) : Measurable (F n) := (ha n).prodMk (hb n)
  let P n := (μ n).map (F n)
  have hP₁ (n : ℕ) : (P n).map Prod.fst=(μ n).map (a n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_fst (hF n)
  have hP₂ (n : ℕ) : (P n).map Prod.snd=(μ n).map (b n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_snd (hF n)
  change Tendsto P atTop (𝓝 (A.prod B))
  refine tendsto_probabilityMeasure_prod_of_characteristicCovariance P A B
    (hA.congr fun n ↦ (hP₁ n).symm) (hB.congr fun n ↦ (hP₂ n).symm) ?_
  ·
    intro f
    let f₁ := f.comp (ContinuousLinearMap.inl ℝ ℝ E)
    let f₂ := f.comp (ContinuousLinearMap.inr ℝ ℝ E)
    let ξ := f₁ 1
    let c (n : ℕ) (x : X n) := Complex.exp (Complex.I*(↑(ξ*a n x):ℂ))
    let g : C(G,ℂ) := ⟨fun y ↦ Complex.exp (Complex.I*(f₂ (e y):ℂ)),
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (f₂.continuous.comp he)))⟩
    have hξ (v : ℝ) : f₁ v=ξ*v := by
      calc
        _ = f₁ (v • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
        _ = ξ*v := by rw [map_smul,smul_eq_mul,mul_comm]
    have hChar (n : ℕ) (x : X n) :
        Complex.exp ((f (F n x):ℂ)*Complex.I)=c n x*g (u n x) := by
      have h := f.comp_inl_add_comp_inr (F n x)
      change f₁ (a n x)+f₂ (b n x)=f (F n x) at h
      rw [← h,hξ,Complex.ofReal_add,add_mul,Complex.exp_add]
      simp only [c,g,ContinuousMap.coe_mk,b,Function.comp_def,mul_comm _ Complex.I]
    have h01 (n : ℕ) :
        charFunDual (P n : Measure (ℝ×E)) f=∫ x,c n x*g (u n x) ∂(μ n:Measure (X n)) := by
      rw [charFunDual_apply,ProbabilityMeasure.toMeasure_map,integral_map (hF n).aemeasurable]
      · exact integral_congr_ae (ae_of_all _ (hChar n))
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp f.continuous).mul continuous_const)).aestronglyMeasurable
    have h1 (n : ℕ) :
        charFunDual ((P n).map Prod.fst : Measure ℝ) f₁=∫ x,c n x ∂(μ n:Measure (X n)) := by
      rw [hP₁,charFunDual_apply,ProbabilityMeasure.toMeasure_map,integral_map (ha n).aemeasurable]
      · simp only [hξ,c,mul_comm _ Complex.I]
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp f₁.continuous).mul continuous_const)).aestronglyMeasurable
    have h2 (n : ℕ) :
        charFunDual ((P n).map Prod.snd : Measure E) f₂=∫ x,g (u n x) ∂(μ n:Measure (X n)) := by
      rw [hP₂,charFunDual_apply,ProbabilityMeasure.toMeasure_map,integral_map (hb n).aemeasurable]
      · simp only [b,Function.comp_def,g,ContinuousMap.coe_mk,mul_comm _ Complex.I]
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp f₂.continuous).mul continuous_const)).aestronglyMeasurable
    change Tendsto (fun n ↦ charFunDual (P n : Measure (ℝ×E)) f-
      charFunDual ((P n).map Prod.fst : Measure ℝ) f₁ *
        charFunDual ((P n).map Prod.snd : Measure E) f₂) atTop (𝓝 0)
    simp_rw [h01,h1,h2]
    exact hCov ξ g

set_option maxHeartbeats 18000000 in
theorem tendsto_probabilityMeasure_markedCompact_of_charCovariance
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)] {G E : Type*}
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E]
    (e : G→E) (he : IsClosedEmbedding e) (μ : ∀ n,ProbabilityMeasure (X n))
    (a : ∀ n,X n→ℝ) (u : ∀ n,X n→G) (ha : ∀ n,Measurable (a n)) (hu : ∀ n,Measurable (u n))
    (A : ProbabilityMeasure ℝ) (B : ProbabilityMeasure G)
    (hA : Tendsto (fun n ↦ (μ n).map (a n)) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ (μ n).map (u n)) atTop (𝓝 B))
    (hCov : ∀ (ξ : ℝ) (g : C(G,ℂ)),
      let c n (x : X n) := Complex.exp (Complex.I*(↑(ξ*a n x):ℂ))
      Tendsto (fun n ↦ (∫ x,c n x*g (u n x) ∂(μ n:Measure (X n)))-
        (∫ x,c n x ∂(μ n:Measure (X n)))*(∫ x,g (u n x) ∂(μ n:Measure (X n)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (a n x,u n x))) atTop (𝓝 (A.prod B)) := by
  let P n := (μ n).map (fun x ↦ (a n x,e (u n x)))
  have hB' : Tendsto (fun n ↦ (μ n).map (e ∘ u n)) atTop (𝓝 (B.map e)) := by
    have h := (ProbabilityMeasure.continuous_map he.continuous).tendsto B |>.comp hB
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    exact Measure.map_map he.continuous.measurable (hu n)
  have hP : Tendsto P atTop (𝓝 (A.prod (B.map e))) :=
    tendsto_probabilityMeasure_markedEmbedded_of_charCovariance e he.continuous μ a u ha hu
      A (B.map e) hA hB' hCov
  let K : ℝ×G→ℝ×E := Prod.map id e
  have hK : IsClosedEmbedding K := IsClosedEmbedding.id.prodMap he
  let J n := (μ n).map (fun x ↦ (a n x,u n x))
  have hJ (n : ℕ) : (J n).map K=P n := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hK.continuous.measurable ((ha n).prodMk (hu n))
  have hKB : (A.prod B).map K=A.prod (B.map e) := by
    have hId : A.map id=A := ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [show K=Prod.map id e from rfl,← ProbabilityMeasure.map_prod_map A B measurable_id he.continuous.measurable,hId]
  have hEmb : IsEmbedding (fun P : ProbabilityMeasure (ℝ×G) ↦ P.map K) := by
    have hFM := MeasureTheory.FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure K hK
    have hC := hFM.comp (ProbabilityMeasure.toFiniteMeasure_isEmbedding (ℝ×G))
    exact (IsEmbedding.of_comp_iff (ProbabilityMeasure.toFiniteMeasure_isEmbedding (ℝ×E))).mp hC
  apply hEmb.tendsto_nhds_iff.mpr
  change Tendsto (fun n ↦ (J n).map K) atTop (𝓝 ((A.prod B).map K))
  simp_rw [hJ,hKB]
  exact hP

end NHBandPoisson
