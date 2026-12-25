module

public import NHBandPoisson.PlanarPoissonWindows

/-! A Poisson number of independent observations on a measurable
space has the corresponding Poisson Laplace functional. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace NHBandPoisson

noncomputable section

variable {X : Type*} [MeasurableSpace X]

abbrev PoissonIIDSample (X : Type*) := ℕ × (ℕ→X)

def poissonIIDLaw (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] : Measure (PoissonIIDSample X) :=
  (poissonMeasure a).prod (Measure.infinitePi (fun _ : ℕ ↦ ν))

instance (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] : IsProbabilityMeasure (poissonIIDLaw a ν) :=
  inferInstanceAs (IsProbabilityMeasure ((poissonMeasure a).prod (Measure.infinitePi (fun _ : ℕ ↦ ν))))

def poissonIIDLaplace (f : X→ℝ) (p : PoissonIIDSample X) : ℝ :=
  Real.exp (-(∑ i∈Finset.range p.1,f (p.2 i)))

theorem measurable_poissonIIDLaplace {f : X→ℝ} (hf : Measurable f) : Measurable (poissonIIDLaplace f) := by
  apply measurable_from_prod_countable_right
  intro n
  exact Real.continuous_exp.measurable.comp
    ((Finset.range n).measurable_fun_sum fun i _ ↦ hf.comp (measurable_pi_apply i)).neg

theorem integral_fixedSizeIIDLaplace (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ)
    {f : X→ℝ} (hf : Measurable f) :
    (∫ samples : ℕ→X,poissonIIDLaplace f (n,samples)
      ∂Measure.infinitePi (fun _ ↦ ν))=(∫ x,Real.exp (-f x) ∂ν)^n := by
  let s := Finset.range n
  let g (x : X) := Real.exp (-f x)
  let G (x : s→X) := ∏ i : s,g (x i)
  have hg : Measurable g := Real.continuous_exp.measurable.comp hf.neg
  have hG : Measurable G := Finset.univ.measurable_fun_prod fun i _ ↦ hg.comp (measurable_pi_apply i)
  have he (x : ℕ→X) : poissonIIDLaplace f (n,x)=G (s.restrict x) := by
    change Real.exp (-(∑ i∈s,f (x i)))=_
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    exact (Finset.prod_coe_sort s (fun i ↦ Real.exp (-f (x i)))).symm
  simp_rw [he]
  rw [integral_restrict_infinitePi (fun _ : ℕ ↦ ν) (s:=s) hG.aestronglyMeasurable]
  exact (integral_fintype_prod_eq_pow g).trans (by simp [s,g])

theorem integral_poissonIIDLaplace (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X→ℝ} (hf : Measurable f) (hf₀ : ∀ x,0≤f x) :
    (∫ p,poissonIIDLaplace f p ∂poissonIIDLaw a ν)=Real.exp (-((a:ℝ)*(∫ x,1-Real.exp (-f x) ∂ν))) := by
  let g (x : X) := Real.exp (-f x)
  have hG : Integrable g ν := Integrable.of_bound (Real.continuous_exp.measurable.comp hf.neg).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      change ‖Real.exp (-f x)‖≤1
      rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hf₀ x))
  have hF : Integrable (poissonIIDLaplace f) (poissonIIDLaw a ν) :=
    Integrable.of_bound (measurable_poissonIIDLaplace hf).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [poissonIIDLaplace,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ hf₀ (p.2 i)))
  unfold poissonIIDLaw
  rw [integral_prod _ hF]
  simp_rw [integral_fixedSizeIIDLaplace ν _ hf]
  rw [PlanarPoissonWindow.integral_poisson_pow]
  change _=Real.exp (-((a:ℝ)*(∫ x,1-g x ∂ν)))
  rw [integral_sub (integrable_const _) hG]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  congr 1
  ring

end

end NHBandPoisson
