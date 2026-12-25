module

public import NHBandPoisson.WeightedCountGeneratingLimit
public import NHBandPoisson.ProportionalPoissonConditionedPositions

/-! Conditioning a Poisson sample on its size leaves the independent
position distribution unchanged. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem integral_cond_eq_weightedCountAtom_div
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (C : X→ℕ) (F : X→ℝ) (m : ℕ) :
    (∫ x,F x ∂cond μ {x | C x=m})=
      weightedCountAtom μ C F m/μ.real {x | C x=m} := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
  rfl

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
private theorem poissonIID_fst_atom_eq_prod (m : ℕ) :
    {p : PoissonIIDSample X | p.1=m}=({m} : Set ℕ) ×ˢ (univ : Set (ℕ→X)) := by
  ext p
  simp

theorem poissonIIDLaw_real_fst_atom (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (m : ℕ) :
    (poissonIIDLaw a ν).real {p | p.1=m}=(poissonMeasure a).real {m} := by
  rw [poissonIID_fst_atom_eq_prod,measureReal_def,poissonIIDLaw,Measure.prod_prod,measure_univ,mul_one]
  rfl

theorem cond_poissonIIDLaw_fst_atom (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (m : ℕ)
    (ha : 0<a) :
    cond (poissonIIDLaw a ν) {p | p.1=m}=(Measure.dirac m).prod (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  have hE : {p : PoissonIIDSample X | p.1=m}=Prod.fst ⁻¹' ({m} : Set ℕ) := by
    ext p
    simp
  have hm : (poissonMeasure a) {m}≠0 := fun hm ↦
    (poissonMeasure_real_singleton_pos m ha).ne' (by simp [measureReal_def,hm])
  rw [hE,poissonIIDLaw,cond_prod_preimage_fst,ProbabilityTheory.cond,Measure.restrict_singleton,
    smul_smul,ENNReal.inv_mul_cancel hm (measure_ne_top _ _),one_smul]

theorem integral_cond_poissonIIDLaplace (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (m : ℕ) (ha : 0<a) {f : X→ℝ} (hf : Measurable f) (h₀ : ∀ x,0≤f x) :
    (∫ p,poissonIIDLaplace f p ∂cond (poissonIIDLaw a ν) {p | p.1=m})=
      (∫ x,Real.exp (-f x) ∂ν)^m := by
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hI : Integrable (poissonIIDLaplace f) ((Measure.dirac m).prod ρ) := by
    apply Integrable.of_bound (measurable_poissonIIDLaplace hf).aestronglyMeasurable 1
    apply ae_of_all
    intro p
    rw [poissonIIDLaplace,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ h₀ (p.2 i))
  rw [cond_poissonIIDLaw_fst_atom a ν m ha,integral_prod _ hI,integral_dirac]
  exact integral_fixedSizeIIDLaplace ν m hf

end NHBandPoisson
