module

public import NHBandPoisson.PoissonIIDSample
public import NHBandPoisson.PlanarPoissonBorelWindowMean

/-! A Poisson sample hits a measurable set with probability at most
the corresponding intensity. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

def poissonIIDWindowCount (D : Set X) (p : PoissonIIDSample X) : ℝ≥0∞ :=
  ∑ i∈Finset.range p.1,D.indicator (1:X→ℝ≥0∞) (p.2 i)

theorem measurable_poissonIIDWindowCount {D : Set X} (hD : MeasurableSet D) :
    Measurable (poissonIIDWindowCount D) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (Finset.range n).measurable_fun_sum fun i _ ↦ (measurable_const.indicator hD).comp (measurable_pi_apply i)

theorem lintegral_poissonIIDWindowCount (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {D : Set X} (hD : MeasurableSet D) :
    (∫⁻ p,poissonIIDWindowCount D p ∂poissonIIDLaw r ν)=(r:ℝ≥0∞)*ν D := by
  let π := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let f := D.indicator (1:X→ℝ≥0∞)
  have hF : Measurable f := measurable_const.indicator hD
  have hMean (i : ℕ) : (∫⁻ x : ℕ→X,f (x i) ∂π)=ν D := by
    calc
      _=(∫⁻ p,f p ∂ν) :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).lintegral_comp hF
      _=_ := lintegral_indicator_one hD
  have hInner (n : ℕ) : (∫⁻ x : ℕ→X,poissonIIDWindowCount D (n,x) ∂π)=(n:ℝ≥0∞)*ν D := by
    change (∫⁻ x : ℕ→X,∑ i∈Finset.range n,f (x i) ∂π)=_
    have hm (i : ℕ) : Measurable (fun x : ℕ→X ↦ f (x i)) := hF.comp (measurable_pi_apply i)
    rw [lintegral_finsetSum _ (fun i _ ↦ hm i)]
    simp only [hMean,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (∫⁻ p,poissonIIDWindowCount D p ∂(poissonMeasure r).prod π)=_
  rw [lintegral_prod _ (measurable_poissonIIDWindowCount hD).aemeasurable]
  simp_rw [hInner]
  rw [lintegral_mul_const _ Measurable.of_discrete,lintegral_natCast_poissonMeasure]

def poissonIIDHits (D : Set X) : Set (PoissonIIDSample X) := {p | ∃ i<p.1,p.2 i∈D}

theorem measurableSet_poissonIIDHits {D : Set X} (hD : MeasurableSet D) :
    MeasurableSet (poissonIIDHits D) := by
  have hU : poissonIIDHits D=⋃ i : ℕ,{p : PoissonIIDSample X | i<p.1}∩
      (fun p : PoissonIIDSample X ↦ p.2 i) ⁻¹' D := by
    ext p
    simp [poissonIIDHits]
  rw [hU]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_lt measurable_const measurable_fst).inter
    (((measurable_pi_apply i).comp measurable_snd) hD)

theorem poissonIIDLaw_hits_le (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {D : Set X} (hD : MeasurableSet D) :
    poissonIIDLaw r ν (poissonIIDHits D)≤(r:ℝ≥0∞)*ν D := by
  rw [← lintegral_poissonIIDWindowCount r ν hD,← lintegral_indicator_one (measurableSet_poissonIIDHits hD)]
  apply lintegral_mono
  intro p
  by_cases hp : p∈poissonIIDHits D
  · rw [indicator_of_mem hp,Pi.one_apply]
    obtain ⟨i,hi,hp⟩ := hp
    have hOne : D.indicator (1:X→ℝ≥0∞) (p.2 i)=1 := indicator_of_mem hp _
    rw [← hOne]
    change D.indicator (1:X→ℝ≥0∞) (p.2 i)≤∑ j∈Finset.range p.1,D.indicator (1:X→ℝ≥0∞) (p.2 j)
    exact Finset.single_le_sum (f:=fun j ↦ D.indicator (1:X→ℝ≥0∞) (p.2 j))
      (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hi)
  · rw [indicator_of_notMem hp]
    exact zero_le

theorem ae_poissonIIDLaw_zero_count (ν : Measure X) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂poissonIIDLaw 0 ν,p.1=0 := by
  have hm : Measurable (fun k : ℕ ↦ (k:ℝ≥0∞)) := Measurable.of_discrete
  have hInt : (∫⁻ k : ℕ,(k:ℝ≥0∞) ∂poissonMeasure 0)=0 := by
    rw [lintegral_natCast_poissonMeasure,ENNReal.coe_zero]
  have hN : ∀ᵐ k : ℕ ∂poissonMeasure 0,k=0 :=
    ((lintegral_eq_zero_iff hm).mp hInt).mono (fun k hk ↦ by
      change (k:ℝ≥0∞)=0 at hk
      exact_mod_cast hk)
  have hP := measurePreserving_fst (μ:=poissonMeasure 0) (ν:=Measure.infinitePi (fun _ : ℕ ↦ ν))
  exact hP.quasiMeasurePreserving.ae hN

end NHBandPoisson
