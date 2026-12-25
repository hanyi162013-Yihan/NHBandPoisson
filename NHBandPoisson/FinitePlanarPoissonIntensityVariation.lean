module

public import NHBandPoisson.FinitePlanarPoissonSuperposition
public import NHBandPoisson.ProductProbabilityVariation
public import Mathlib.MeasureTheory.Measure.Sub

/-! Adding a finite intensity changes the law by at most the mass
of the additional intensity. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson.FinitePlanarPoisson

open PlanarVagueMeasure

theorem stateLaw_real_nonzero_count (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (stateLaw σ).real {p | p.1≠0}=1-Real.exp (-(rate σ:ℝ)) := by
  let P := poissonMeasure (rate σ)
  have hMP : MeasurePreserving Prod.fst (stateLaw σ) P :=
    measurePreserving_fst (μ:=P) (ν:=Measure.infinitePi (fun _ : ℕ ↦ positions σ))
  have hS : MeasurableSet ({0}:Set ℕ) := measurableSet_singleton _
  have he : (stateLaw σ).real {p | p.1≠0}=P.real ({0}:Set ℕ)ᶜ :=
    congrArg ENNReal.toReal (hMP.measure_preimage hS.compl.nullMeasurableSet)
  rw [he,measureReal_compl hS,probReal_univ]
  unfold P
  rw [poissonMeasure_real_singleton]
  simp

set_option maxHeartbeats 1100000 in
theorem abs_law_add_measureReal_sub_le (σ τ : Measure ℂ) [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (S : Set PlanarVagueMeasure) (hS : MeasurableSet S) :
    |(law (σ+τ):Measure PlanarVagueMeasure).real S-(law σ:Measure PlanarVagueMeasure).real S|≤
      (τ univ).toReal := by
  let μ := (stateLaw σ).prod (stateLaw τ)
  let F (p : State×State) := add (configuration p.1) (configuration p.2)
  let G (p : State×State) := configuration p.1
  let B : Set (State×State) := {p | p.2.1≠0}
  have hF : Continuous F := continuous_add.comp
    ((continuous_configuration.comp continuous_fst).prodMk (continuous_configuration.comp continuous_snd))
  have hG : Continuous G := continuous_configuration.comp continuous_fst
  have hGmap : μ.map G=(law σ:Measure PlanarVagueMeasure) :=
    ((measurePreserving_state_configuration σ).comp
      (measurePreserving_fst (μ:=stateLaw σ) (ν:=stateLaw τ))).map_eq
  have hAgree (p : State×State) (hp : p∉B) : F p=G p := by
    have he : p.2.1=0 := by simpa [B] using hp
    have hZero : configuration p.2=empty := by
      have hs : p.2=(0,p.2.2) := Prod.ext he rfl
      rw [hs,configuration_zero]
    unfold F G
    rw [hZero,add_empty]
  rw [law_add_eq_map_state_add σ τ,← hGmap]
  change |(μ.map F).real S-(μ.map G).real S|≤_
  refine (abs_measureReal_map_sub_le_of_agree_outside μ hF.measurable hG.measurable hS hAgree).trans ?_
  have hMP : MeasurePreserving Prod.snd μ (stateLaw τ) :=
    measurePreserving_snd (μ:=stateLaw σ) (ν:=stateLaw τ)
  have hB : MeasurableSet ({q : State | q.1≠0}) :=
    (measurableSet_singleton (0:ℕ)).compl.preimage measurable_fst
  have he : μ.real B=(stateLaw τ).real {p | p.1≠0} :=
    congrArg ENNReal.toReal (hMP.measure_preimage hB.nullMeasurableSet)
  rw [he,stateLaw_real_nonzero_count]
  change 1-Real.exp (-((τ univ).toReal))≤(τ univ).toReal
  linarith only [Real.add_one_le_exp (-((τ univ).toReal))]

theorem abs_law_measureReal_sub_le_of_intensity_le {σ τ : Measure ℂ}
    [IsFiniteMeasure σ] [IsFiniteMeasure τ] (h : σ≤τ) (S : Set PlanarVagueMeasure) (hS : MeasurableSet S) :
    |(law τ:Measure PlanarVagueMeasure).real S-(law σ:Measure PlanarVagueMeasure).real S|≤
      (τ univ).toReal-(σ univ).toReal := by
  have he : σ+(τ-σ)=τ := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le h
  have ht := abs_law_add_measureReal_sub_le σ (τ-σ) S hS
  have hLaw : (law (σ+(τ-σ)):Measure PlanarVagueMeasure)=(law τ:Measure PlanarVagueMeasure) :=
    congrArg (fun ρ : Measure ℂ ↦ (stateLaw ρ).map configuration) he
  rw [hLaw,Measure.sub_apply MeasurableSet.univ h,ENNReal.toReal_sub_of_le (h univ) (measure_ne_top τ _)] at ht
  exact ht

end NHBandPoisson.FinitePlanarPoisson
