module

public import NHBandPoisson.FinitePoissonPaddedState

/-! An arbitrary finite sample can first be replaced by its one-hit
intensity. Replacing that Bernoulli sample by a Poisson sample adds
at most the square of the one-hit probability to the error. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

def collapseMultiple (p : State) : State :=
  if p.1=1 then pointState (p.2 0) else emptyState

theorem measurable_collapseMultiple : Measurable collapseMultiple := by
  apply Measurable.ite ((measurableSet_singleton (1:ℕ)).preimage measurable_fst)
  · exact measurable_pointState.comp ((measurable_pi_apply 0).comp measurable_snd)
  · exact measurable_const

theorem collapseMultiple_eq_of_padState_eq {p : State} (hPad : padState p=p) (hp : p.1<2) :
    collapseMultiple p=p := by
  by_cases he : p.1=1
  · have hOne : p=(1,p.2) := Prod.ext he rfl
    have hPoint : padState p=pointState (p.2 0) := by rw [hOne,padState_one]
    rw [collapseMultiple,ite_eq_left he,← hPoint,hPad]
  · have hZero : p.1=0 := by omega
    have hEmpty : padState p=emptyState := by rw [show p=(0,p.2) from Prod.ext hZero rfl,padState_zero]
    rw [collapseMultiple,ite_eq_right he,← hEmpty,hPad]

variable {Ω : Type*} [MeasurableSpace Ω]

def oneHitIntensity (μ : Measure Ω) (X : Ω→State) : Measure ℂ :=
  (μ.restrict {ω | (X ω).1=1}).map (fun ω ↦ (X ω).2 0)

instance (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω→State) : IsFiniteMeasure (oneHitIntensity μ X) :=
  inferInstanceAs (IsFiniteMeasure ((μ.restrict {ω | (X ω).1=1}).map (fun ω ↦ (X ω).2 0)))

theorem oneHitIntensity_univ (μ : Measure Ω) {X : Ω→State} (hX : Measurable X) :
    oneHitIntensity μ X univ=μ {ω | (X ω).1=1} := by
  have h₀ : Measurable (fun ω ↦ (X ω).2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp hX)
  rw [oneHitIntensity,Measure.map_apply h₀ MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]

theorem oneHitIntensity_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω→State}
    (hX : Measurable X) : oneHitIntensity μ X univ≤1 := by
  rw [oneHitIntensity_univ μ hX]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

set_option maxHeartbeats 1250000 in
theorem map_collapseMultiple_eq_bernoulliStateLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→State} (hX : Measurable X) :
    μ.map (collapseMultiple ∘ X)=
      bernoulliStateLaw (oneHitIntensity μ X) (oneHitIntensity_le_one μ hX) := by
  let H : Set Ω := {ω | (X ω).1=1}
  let σ := oneHitIntensity μ X
  let F := collapseMultiple ∘ X
  let Z (ω : Ω) := (X ω).2 0
  have hH : MeasurableSet H := (measurableSet_singleton (1:ℕ)).preimage (measurable_fst.comp hX)
  have hF : Measurable F := measurable_collapseMultiple.comp hX
  have hZ : Measurable Z := (measurable_pi_apply 0).comp (measurable_snd.comp hX)
  have h₁ : (μ.restrict H).map F=σ.map pointState := by
    have he : F=ᵐ[μ.restrict H] pointState ∘ Z := by
      filter_upwards [ae_restrict_mem hH] with ω hω
      change collapseMultiple (X ω)=pointState (Z ω)
      rw [collapseMultiple,ite_eq_left (show (X ω).1=1 from hω)]
    rw [Measure.map_congr he,← Measure.map_map measurable_pointState hZ]
    rfl
  have h₀ : (μ.restrict Hᶜ).map F=(1-σ univ) • Measure.dirac emptyState := by
    have he : F=ᵐ[μ.restrict Hᶜ] fun _ ↦ emptyState := by
      filter_upwards [ae_restrict_mem hH.compl] with ω hω
      change collapseMultiple (X ω)=emptyState
      rw [collapseMultiple,ite_eq_right (show (X ω).1≠1 from hω)]
    rw [Measure.map_congr he,Measure.map_const,Measure.restrict_apply_univ,
      measure_compl hH (measure_ne_top μ _),measure_univ]
    rw [show σ univ=μ H from oneHitIntensity_univ μ hX]
  rw [bernoulliStateLaw_eq_empty_add_point]
  change μ.map F=(1-σ univ) • Measure.dirac emptyState+σ.map pointState
  have he : (μ.restrict Hᶜ+μ.restrict H).map F=μ.map F :=
    congrArg (fun ν : Measure Ω ↦ ν.map F) (by rw [add_comm,Measure.restrict_add_restrict_compl hH])
  rw [← he,Measure.map_add _ _ hF,h₀,h₁]

theorem abs_map_sub_paddedStateLaw_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→State} (hX : Measurable X) (hPad : ∀ ω,padState (X ω)=X ω)
    {S : Set State} (hS : MeasurableSet S) :
    |(μ.map X).real S-(paddedStateLaw (oneHitIntensity μ X)).real S|≤
      μ.real {ω | 2≤(X ω).1}+((oneHitIntensity μ X) univ).toReal^2 := by
  let σ := oneHitIntensity μ X
  let B : Set Ω := {ω | 2≤(X ω).1}
  let F := collapseMultiple ∘ X
  have hF : Measurable F := measurable_collapseMultiple.comp hX
  have he (ω : Ω) (hω : ω∉B) : X ω=F ω :=
    (collapseMultiple_eq_of_padState_eq (hPad ω) (lt_of_not_ge hω)).symm
  have h₁ := abs_measureReal_map_sub_le_of_agree_outside μ hX hF hS he
  have h₂ := abs_bernoulliStateLaw_sub_paddedStateLaw_le σ (oneHitIntensity_le_one μ hX) S hS
  rw [← map_collapseMultiple_eq_bernoulliStateLaw μ hX] at h₂
  exact (abs_sub_le _ ((μ.map F).real S) _).trans (add_le_add h₁ h₂)

end

end NHBandPoisson.FinitePlanarPoisson
