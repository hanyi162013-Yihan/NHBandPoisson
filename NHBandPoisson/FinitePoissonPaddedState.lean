module

public import NHBandPoisson.FinitePlanarPoissonIntensityVariation
public import NHBandPoisson.BernoulliPoissonCountVariation

/-! A finite sample can be represented by a count and padded positions.
The Bernoulli sample has only its empty and one-point components. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

def emptyState : State := (0,fun _ ↦ (0:ℂ))

def pointState (z : ℂ) : State := (1,fun j ↦ if j=0 then z else 0)

def padState (p : State) : State := (p.1,fun j ↦ if j<p.1 then p.2 j else 0)

theorem measurable_pointState : Measurable pointState := by
  apply measurable_const.prodMk
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun z : ℂ ↦ if i=0 then z else 0)
  by_cases h : i=0
  · rw [show (fun z : ℂ ↦ if i=0 then z else 0)=id from funext (fun z ↦ ite_eq_left h)]
    exact measurable_id
  · rw [show (fun z : ℂ ↦ if i=0 then z else 0)=(fun _ : ℂ ↦ (0:ℂ)) from
      funext (fun z ↦ ite_eq_right h)]
    exact measurable_const

theorem measurable_padState : Measurable padState := by
  apply measurable_fst.prodMk
  apply measurable_pi_iff.mpr
  intro i
  exact Measurable.ite
    ((show MeasurableSet ({n : ℕ | i<n}) from Set.to_countable _ |>.measurableSet).preimage measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd) measurable_const

theorem padState_zero (x : ℕ→ℂ) : padState (0,x)=emptyState := by
  apply Prod.ext
  · rfl
  · funext j
    simp [padState,emptyState]

theorem padState_one (x : ℕ→ℂ) : padState (1,x)=pointState (x 0) := by
  apply Prod.ext
  · rfl
  · funext j
    by_cases h : j=0
    · subst j
      simp [padState,pointState]
    · simp [padState,pointState,h]

theorem configuration_padState (p : State) : configuration (padState p)=configuration p := by
  apply PlanarVagueMeasure.ext_measure
  rw [measure_configuration,measure_configuration]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i<p.1 := Finset.mem_range.mp hi
  simp [padState,h]

theorem mass_smul_positions (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (σ univ) • positions σ=σ := by
  by_cases h : σ univ=0
  · have he : σ=0 := Measure.measure_univ_eq_zero.mp h
    simp [he]
  · rw [positions,ite_eq_right h,smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top σ _),one_smul]

def subunitRate (σ : Measure ℂ) (h : σ univ≤1) : Set.Icc (0:ℝ) 1 :=
  ⟨(σ univ).toReal,ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h)⟩

theorem toNNReal_subunitRate (σ : Measure ℂ) (h : σ univ≤1) :
    unitInterval.toNNReal (subunitRate σ h)=rate σ := rfl

def bernoulliStateLaw (σ : Measure ℂ) (h : σ univ≤1) : Measure State :=
  ((bernoulliMeasure (1:ℕ) 0 (subunitRate σ h)).prod
    (Measure.infinitePi (fun _ : ℕ ↦ positions σ))).map padState

def paddedStateLaw (σ : Measure ℂ) : Measure State := (stateLaw σ).map padState

instance (σ : Measure ℂ) [IsFiniteMeasure σ] (h : σ univ≤1) :
    IsProbabilityMeasure (bernoulliStateLaw σ h) :=
  (Measure.isProbabilityMeasure_map_iff measurable_padState.aemeasurable).mpr inferInstance

instance (σ : Measure ℂ) [IsFiniteMeasure σ] : IsProbabilityMeasure (paddedStateLaw σ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_padState.aemeasurable).mpr inferInstance

theorem abs_bernoulliStateLaw_sub_paddedStateLaw_le (σ : Measure ℂ) [IsFiniteMeasure σ]
    (h : σ univ≤1) (S : Set State) (hS : MeasurableSet S) :
    |(bernoulliStateLaw σ h).real S-(paddedStateLaw σ).real S|≤(σ univ).toReal ^ 2 := by
  let P := bernoulliMeasure (1:ℕ) 0 (subunitRate σ h)
  let Q := poissonMeasure (rate σ)
  let μ := Measure.infinitePi (fun _ : ℕ ↦ positions σ)
  have he (T : Set ℕ) (_ : MeasurableSet T) : |P.real T-Q.real T|≤(σ univ).toReal ^ 2 := by
    have ht := abs_bernoulliMeasure_sub_poissonMeasure_real_le (subunitRate σ h) T
    rwa [toNNReal_subunitRate] at ht
  change |((P.prod μ).map padState).real S-((Q.prod μ).map padState).real S|≤_
  rw [measureReal_def,measureReal_def,Measure.map_apply measurable_padState hS,Measure.map_apply measurable_padState hS]
  exact abs_prod_measureReal_sub_le_of_same_snd P Q μ he (hS.preimage measurable_padState)

set_option maxHeartbeats 1250000 in
theorem bernoulliStateLaw_eq_empty_add_point (σ : Measure ℂ) [IsFiniteMeasure σ] (hσ : σ univ≤1) :
    bernoulliStateLaw σ hσ=(1-σ univ) • Measure.dirac emptyState+σ.map pointState := by
  let p := subunitRate σ hσ
  let μ := Measure.infinitePi (fun _ : ℕ ↦ positions σ)
  have hp : ((unitInterval.toNNReal p:ℝ≥0):ℝ≥0∞)=σ univ := by
    rw [show unitInterval.toNNReal p=rate σ from toNNReal_subunitRate σ hσ]
    exact ENNReal.coe_toNNReal (measure_ne_top σ _)
  have hp₁ : (unitInterval.toNNReal p:ℝ≥0)≤1 := by
    exact_mod_cast p.property.2
  have hp' : ((unitInterval.toNNReal (unitInterval.symm p):ℝ≥0):ℝ≥0∞)=1-σ univ := by
    have he : unitInterval.toNNReal (unitInterval.symm p)=1-unitInterval.toNNReal p := by
      apply NNReal.eq
      rw [unitInterval.coe_toNNReal,unitInterval.coe_symm_eq,NNReal.coe_sub hp₁,NNReal.coe_one,unitInterval.coe_toNNReal]
    rw [he,ENNReal.coe_sub,ENNReal.coe_one,hp]
  have hPair (n : ℕ) : Measurable (Prod.mk n : (ℕ→ℂ)→State) := measurable_const.prodMk measurable_id
  have hM0 : ((Measure.dirac (0:ℕ)).prod μ).map padState=Measure.dirac emptyState := by
    rw [Measure.dirac_prod,Measure.map_map measurable_padState (hPair 0)]
    have he : padState ∘ (Prod.mk 0 : (ℕ→ℂ)→State)=fun _ ↦ emptyState :=
      funext padState_zero
    rw [he,Measure.map_const,measure_univ,one_smul]
  have hM1 : ((Measure.dirac (1:ℕ)).prod μ).map padState=(positions σ).map pointState := by
    rw [Measure.dirac_prod,Measure.map_map measurable_padState (hPair 1)]
    have he : padState ∘ (Prod.mk 1 : (ℕ→ℂ)→State)=pointState ∘ fun x ↦ x 0 :=
      funext padState_one
    rw [he,← Measure.map_map measurable_pointState (measurable_pi_apply _)]
    unfold μ
    rw [Measure.infinitePi_map_eval]
  change ((bernoulliMeasure (1:ℕ) 0 p).prod μ).map padState=_
  rw [bernoulliMeasure_def,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_add _ _ measurable_padState,
    Measure.map_smul _ measurable_padState.aemeasurable,Measure.map_smul _ measurable_padState.aemeasurable,
    hM0,hM1]
  change ((unitInterval.toNNReal p:ℝ≥0∞) • (positions σ).map pointState)+
      (unitInterval.toNNReal (unitInterval.symm p):ℝ≥0∞) • Measure.dirac emptyState=_
  rw [hp,hp',← Measure.map_smul _ measurable_pointState.aemeasurable,mass_smul_positions,add_comm]

end

end NHBandPoisson.FinitePlanarPoisson
