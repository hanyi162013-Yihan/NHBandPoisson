module

public import NHBandPoisson.DiscreteProbabilityVariation
public import Mathlib.Probability.ConditionalProbability

/-! Uniform convergence of event probabilities is stable under
conditioning on an event with positive limiting probability. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

theorem cond_map_real_apply {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) {F : Ω → X} (hF : Measurable F)
    {S : Set X} (hS : MeasurableSet S) :
    ((cond μ E).map F).real S=μ.real (E∩F ⁻¹' S)/μ.real E := by
  rw [measureReal_def,Measure.map_apply hF hS,cond_apply hE,ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact (div_eq_inv_mul _ _).symm

theorem tendstoUniformly_conditionalEventProbability
    {Ω X : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω) [∀ n,IsProbabilityMeasure (μ n)]
    (ν : Measure Ω) {E : Set Ω} (hE : 0<ν.real E) (F : X → Set Ω)
    (hVar : TendstoUniformly (fun n S ↦ (μ n).real S) (fun S ↦ ν.real S) atTop) :
    TendstoUniformly (fun n x ↦ (μ n).real (E∩F x)/(μ n).real E)
      (fun x ↦ ν.real (E∩F x)/ν.real E) atTop := by
  let d := (ν.real E)⁻¹
  let dₙ (n : ℕ) := ((μ n).real E)⁻¹
  have hd : Tendsto dₙ atTop (𝓝 d) := (hVar.tendsto_at E).inv₀ hE.ne'
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let η := ε/(2*(|d|+1))
  have hη : 0<η := by unfold η; positivity
  have hηd : η * |d|≤ε/2 := by
    have he : η*(|d|+1)=ε/2 := by
      unfold η
      rw [div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity : |d|+1≠0)]
    nlinarith only [he,hη]
  filter_upwards [Metric.tendstoUniformly_iff.mp hVar η hη,Metric.tendsto_nhds.mp hd (ε/2) (by positivity)]
    with n hn hdn x
  let a := (μ n).real (E∩F x)
  let b := ν.real (E∩F x)
  have ha : |a|≤1 :=
    (abs_of_nonneg measureReal_nonneg).trans_le (measureReal_le_one (μ:=μ n))
  have hAbs : |a-b|<η := by
    have h := hn (E∩F x)
    rwa [dist_comm,Real.dist_eq] at h
  have hDist : |dₙ n-d|<ε/2 := by simpa only [Real.dist_eq] using hdn
  rw [dist_comm,Real.dist_eq]
  change |a*dₙ n-b*d|<ε
  calc
    _=|a*(dₙ n-d)+(a-b)*d| := by congr 1; ring
    _≤|a| * |dₙ n-d| + |a-b| * |d| := by simpa only [abs_mul] using abs_add_le (a*(dₙ n-d)) ((a-b)*d)
    _≤|dₙ n-d|+ε/2 :=
      add_le_add ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_right hAbs.le (abs_nonneg _)).trans hηd)
    _<ε := by linarith only [hDist]

end NHBandPoisson
