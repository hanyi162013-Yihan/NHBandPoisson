module

public import NHBandPoisson.FinitePlanarPoissonLaw
public import NHBandPoisson.PlanarPoissonBorelWindowMean

/-! The mean number of marks is the total intensity, and the active
marks lie in any set supporting the intensity. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace NHBandPoisson.FinitePlanarPoisson

private theorem measurable_count_ennreal : Measurable (fun p : State ↦ (p.1:ℝ≥0∞)) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ≥0∞))).comp measurable_fst

theorem lintegral_stateLaw_count (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (∫⁻ p : State,(p.1:ℝ≥0∞) ∂stateLaw σ)=σ univ := by
  have h := measurePreserving_fst (μ:=poissonMeasure (rate σ))
    (ν:=Measure.infinitePi (fun _ : ℕ ↦ positions σ))
  change MeasurePreserving Prod.fst (stateLaw σ) (poissonMeasure (rate σ)) at h
  rw [← lintegral_map (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ≥0∞))) measurable_fst,
    h.map_eq,lintegral_natCast_poissonMeasure,rate,ENNReal.coe_toNNReal (measure_ne_top σ _)]

theorem integrable_stateLaw_count (σ : Measure ℂ) [IsFiniteMeasure σ] :
    Integrable (fun p : State ↦ (p.1:ℝ)) (stateLaw σ) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (μ:=stateLaw σ) measurable_count_ennreal.aemeasurable
    (show (∫⁻ p : State,(p.1:ℝ≥0∞) ∂stateLaw σ)≠∞ by
      rw [lintegral_stateLaw_count]; exact measure_ne_top _ _)
  simpa only [ENNReal.toReal_natCast] using h

theorem integral_stateLaw_count (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (∫ p : State,(p.1:ℝ) ∂stateLaw σ)=σ.real univ := by
  change (∫ p : State,(p.1:ℝ≥0∞).toReal ∂stateLaw σ)=_
  rw [integral_toReal measurable_count_ennreal.aemeasurable
    (ae_of_all _ (fun p : State ↦ ENNReal.natCast_lt_top p.1)),lintegral_stateLaw_count]
  rfl

theorem ae_stateLaw_activeMarks_mem (σ : Measure ℂ) [IsFiniteMeasure σ] {U : Set ℂ}
    (hU : σ Uᶜ=0) : ∀ᵐ p : State ∂stateLaw σ,∀ j∈Finset.range p.1,p.2 j∈U := by
  by_cases hσ : σ univ=0
  · have hN := (lintegral_eq_zero_iff measurable_count_ennreal).mp
      (show (∫⁻ p : State,(p.1:ℝ≥0∞) ∂stateLaw σ)=0 by rw [lintegral_stateLaw_count,hσ])
    filter_upwards [hN] with p hp
    change (p.1:ℝ≥0∞)=0 at hp
    have hp₀ : p.1=0 := by exact_mod_cast hp
    simp [hp₀]
  · have hPos : ∀ᵐ w ∂positions σ,w∈U := by
      rw [ae_iff]
      change positions σ Uᶜ=0
      rw [positions,ite_eq_right hσ,Measure.smul_apply,hU,smul_eq_mul,mul_zero]
    have hAll : ∀ᵐ p : State ∂stateLaw σ,∀ j : ℕ,p.2 j∈U := by
      rw [ae_all_iff]
      intro j
      have hMP : MeasurePreserving (fun p : State ↦ p.2 j) (stateLaw σ) (positions σ) :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ positions σ) j).comp
          (measurePreserving_snd (μ:=poissonMeasure (rate σ))
            (ν:=Measure.infinitePi (fun _ : ℕ ↦ positions σ)))
      exact hMP.quasiMeasurePreserving.ae hPos
    exact hAll.mono fun p hp j _ ↦ hp j

end NHBandPoisson.FinitePlanarPoisson
