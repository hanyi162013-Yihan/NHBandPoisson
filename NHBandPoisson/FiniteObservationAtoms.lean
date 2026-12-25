module

public import NHBandPoisson.FiniteObservationLaplaceConvergence

/-! A selected finite collection of points defines a measurable
finite counting measure in the weak topology. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal

namespace NHBandPoisson.FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T1Space X]
variable {I : Type*}

def ofAtoms (S : Finset I) (x : I→X) : FiniteBorelObservation X :=
  ⟨⟨∑ i∈S,Measure.dirac (x i),inferInstance⟩⟩

theorem integral_ofAtoms (S : Finset I) (x : I→X) (f : X→ℝ) :
    (∫ w,f w ∂((ofAtoms S x).finiteMeasure:Measure X))=∑ i∈S,f (x i) := by
  change (∫ w,f w ∂(∑ i∈S,Measure.dirac (x i)))=_
  rw [integral_finsetSum_measure]
  · exact Finset.sum_congr rfl (fun i _ ↦ integral_dirac f (x i))
  · intro i _
    exact integrable_dirac enorm_lt_top

theorem continuous_ofAtoms (S : Finset I) : Continuous (ofAtoms (X:=X) S) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (isEmbedding_finiteMeasure.isInducing.continuousAt_iff).mpr
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  simp only [Function.comp_apply,integral_ofAtoms]
  exact (continuous_finsetSum S fun i _ ↦ f.continuous.comp (continuous_apply i)).tendsto x

theorem laplace_ofAtoms (S : Finset I) (x : I→X) (f : Test X) :
    (laplace (ofAtoms S x) f:ℝ)=Real.exp (-(∑ i∈S,(f (x i):ℝ))) := by
  rw [laplace_coe_eq_exp_integral,integral_ofAtoms]

open scoped Classical in
def atomCount (S : Finset I) (x : I→X) (D : Set X) : ℕ :=
  (S.filter (fun i ↦ x i∈D)).card

omit [TopologicalSpace X] [BorelSpace X] [T1Space X] in
theorem ofAtoms_measure_eq_atomCount (S : Finset I) (x : I→X) {D : Set X} (hD : MeasurableSet D) :
    ((ofAtoms S x).finiteMeasure:Measure X) D=(atomCount S x D:ℝ≥0∞) := by
  classical
  change (∑ i∈S,Measure.dirac (x i)) D=_
  rw [Measure.finsetSum_apply,atomCount,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i∈D
  · rw [Measure.dirac_apply' _ hD,indicator_of_mem hi,ite_eq_left hi,Pi.one_apply,Nat.cast_one]
  · rw [Measure.dirac_apply' _ hD,indicator_of_notMem hi,ite_eq_right hi,Nat.cast_zero]

omit [TopologicalSpace X] [BorelSpace X] [T1Space X] in
theorem ofAtoms_measureReal_eq_atomCount (S : Finset I) (x : I→X) {D : Set X} (hD : MeasurableSet D) :
    ((ofAtoms S x).finiteMeasure:Measure X).real D=(atomCount S x D:ℝ) := by
  rw [measureReal_def,ofAtoms_measure_eq_atomCount S x hD,ENNReal.toReal_natCast]

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype I]

open scoped Classical in
def ofFilteredAtoms (P : Ω→I→Prop) (x : Ω→I→X) (ω : Ω) : FiniteBorelObservation X :=
  ofAtoms (Finset.univ.filter (P ω)) (x ω)

omit [TopologicalSpace X] [BorelSpace X] [T1Space X] [Fintype I] in
theorem measurable_atomCount (S : Finset I) {x : Ω→I→X} (hx : Measurable x)
    {D : Set X} (hD : MeasurableSet D) : Measurable (fun ω ↦ atomCount S (x ω) D) := by
  classical
  simp only [atomCount,Finset.card_filter]
  exact S.measurable_fun_sum fun i _ ↦
    measurable_const.ite (((measurable_pi_apply i).comp hx) hD) measurable_const

theorem measurable_ofFilteredAtoms [SecondCountableTopology X] {P : Ω→I→Prop} {x : Ω→I→X}
    (hP : ∀ i,MeasurableSet {ω | P ω i}) (hx : Measurable x) :
    Measurable (ofFilteredAtoms P x) := by
  classical
  let T (ω : Ω) := Finset.univ.filter (P ω)
  have hT (S : Finset I) : MeasurableSet {ω | T ω=S} := by
    have hE : {ω | T ω=S}=⋂ i : I,{ω | P ω i↔i∈S} := by
      ext ω
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · intro h i
        rw [← h]
        simp [T]
      · intro h
        exact Finset.ext fun i ↦ by simpa [T] using h i
    rw [hE]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i∈S
    · simpa only [hi,iff_true] using hP i
    · convert (hP i).compl using 1
      ext ω
      simp [hi]
  intro S hS
  have hE : ofFilteredAtoms P x ⁻¹' S=
      ⋃ T₀ : Finset I,{ω | T ω=T₀} ∩ (ofAtoms T₀ ∘ x) ⁻¹' S := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,Function.comp_apply]
    constructor
    · intro h
      exact ⟨T ω,rfl,h⟩
    · rintro ⟨T₀,hT₀,h⟩
      change ofAtoms (T ω) (x ω)∈S
      rwa [hT₀]
  rw [hE]
  exact MeasurableSet.iUnion fun T₀ ↦ (hT T₀).inter (((continuous_ofAtoms T₀).measurable.comp hx) hS)

end NHBandPoisson.FiniteBorelObservation
