module

public import NHBandPoisson.UnitPoissonWindowRestriction
public import NHBandPoisson.PlanarVagueBorelWindowMass

/-! The unit Poisson sample has the Laplace identity for nonnegative
measurable tests supported in a bounded Borel set. -/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators

namespace NHBandPoisson.PlanarVagueMeasure

noncomputable def restrictedBorelLaplace (K : Set ℂ) (g : ℂ→ℝ) (p : PlanarVagueMeasure) : ℝ :=
  Real.exp (-(∫ z,g z ∂p.measure.restrict K))

theorem measurable_restrictedBorelLaplace {K : Set ℂ} (hK : IsCompact K) {g : ℂ→ℝ}
    (hg : Measurable g) (hg₀ : ∀ z,0≤g z) : Measurable (restrictedBorelLaplace K g) := by
  have hLin := (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg)).comp
    (measurable_restrict_compact hK)
  have hEq (p : PlanarVagueMeasure) :
      restrictedBorelLaplace K g p=Real.exp (-((∫⁻ z,ENNReal.ofReal (g z) ∂p.measure.restrict K).toReal)) := by
    unfold restrictedBorelLaplace
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg₀) hg.aestronglyMeasurable]
  rw [funext hEq]
  exact Real.continuous_exp.measurable.comp hLin.ennreal_toReal.neg

end NHBandPoisson.PlanarVagueMeasure

namespace NHBandPoisson.FinitePlanarPoisson

theorem stateLaplace_eq_exp_neg_integral_configuration {g : ℂ→ℝ} (p : State) :
    stateLaplace g p=Real.exp (-(∫ z,g z ∂(configuration p).measure)) := by
  rw [measure_configuration,integral_finsetSum_measure (fun _ _ ↦ integrable_dirac enorm_lt_top)]
  simp only [stateLaplace,integral_dirac]

end NHBandPoisson.FinitePlanarPoisson

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson PlanarVagueMeasure

set_option maxHeartbeats 1550000 in
theorem integral_borelLaplace_of_bounded_support {U : Set ℂ} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) {g : ℂ→ℝ} (hg : Measurable g) (hg₀ : ∀ z,0≤g z)
    (hOut : ∀ z∉U,g z=0) :
    (∫ x,Real.exp (-(∫ z,g z ∂atoms x)) ∂law)=unitPlanarPoissonLaplace g := by
  let K := closure U
  let G := restrictedBorelLaplace K g
  have hK : IsCompact K := hUb.isCompact_closure
  have hG : Measurable G := measurable_restrictedBorelLaplace hK hg hg₀
  have hU₀ (x : State) : Real.exp (-(∫ z,g z ∂atoms x))=G (restrictedConfiguration U x) := by
    change Real.exp (-(∫ z,g z ∂atoms x))=Real.exp (-(∫ z,g z ∂((atoms x).restrict U).restrict K))
    rw [Measure.restrict_restrict hK.measurableSet,inter_eq_right.mpr subset_closure,
      setIntegral_eq_integral_of_forall_compl_eq_zero hOut]
  simp_rw [hU₀]
  change (∫ x,G ((restrictedConfiguration U) x) ∂law)=_
  rw [← integral_map (measurable_restrictedConfiguration hU hUb).aemeasurable hG.aestronglyMeasurable,
    map_law_restrictedConfiguration hU hUb]
  let ρ := (volume:Measure ℂ).restrict U
  let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top hUb).ne
  change (∫ p,G p ∂(stateLaw ρ).map FinitePlanarPoisson.configuration)=_
  rw [integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable
    (f:=G) hG.aestronglyMeasurable]
  have he (p : FinitePlanarPoisson.State) : G (FinitePlanarPoisson.configuration p)=stateLaplace g p := by
    rw [stateLaplace_eq_exp_neg_integral_configuration]
    change Real.exp (-(∫ z,g z ∂(FinitePlanarPoisson.configuration p).measure.restrict K))=_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ hOut z (fun h ↦ hz (subset_closure h)))]
  simp_rw [he,integral_stateLaplace ρ hg hg₀]
  unfold unitPlanarPoissonLaplace
  change Real.exp (-(∫ z in U,1-Real.exp (-g z)))=_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by rw [hOut z hz,neg_zero,Real.exp_zero,sub_self])]

end NHBandPoisson.PlanarPoissonSample
