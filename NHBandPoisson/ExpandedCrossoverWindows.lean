module

public import NHBandPoisson.ExpandedCrossoverSimple
public import NHBandPoisson.CrossoverCountFirstMomentTransport
public import NHBandPoisson.CrossoverCenterProcessInvariance
public import NHBandPoisson.CrossoverCenterIntegerCounts

/-! Simple configurations pass through total variation on every fixed
window. A countable exhaustion gives a single almost-sure event for all
bounded Borel windows, including windows depending on the realization. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open Function
open scoped Topology


def expandedSimplePointMeasure (p : PlanarVagueMeasure) : Prop :=
  ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
    ∃ m : ℕ, ∃ x : Fin m → ℂ, Injective x ∧ p.restrict B = PlanarVagueMeasure.ofFinite x

theorem expandedSimplePointMeasure_of_balls (p : PlanarVagueMeasure)
    (hp : ∀ m : ℕ, p.restrict (closedBall (0:ℂ) m) ∈ finiteSimpleConfigurations) :
    expandedSimplePointMeasure p := by
  intro B hB hb
  obtain ⟨r,hr⟩ := hb.subset_closedBall (0:ℂ)
  obtain ⟨m,hm⟩ := exists_nat_ge r
  let U := closedBall (0:ℂ) m
  have hBU : B ⊆ U := hr.trans (closedBall_subset_closedBall hm)
  obtain ⟨n,x,hx,hx'⟩ := mem_iUnion.mp (hp m)
  have he : (p.restrict U).restrict B = p.restrict B := by
    have h : (p.measure.restrict U).restrict B = p.measure.restrict B := by
      rw [Measure.restrict_restrict hB,inter_eq_left.mpr hBU]
    exact (show ∀ (p q : PlanarVagueMeasure), p.measure = q.measure → p=q from by
      rintro ⟨p,hp⟩ ⟨q,hq⟩ he
      cases he
      rfl) _ _ h
  have h := finiteSimpleConfigurations_restrict hx hB
  rw [hx',he] at h
  obtain ⟨j,y,hy,hy'⟩ := mem_iUnion.mp h
  exact ⟨j,y,hy,hy'.symm⟩

theorem IsCrossoverCenterPointProcess.ae_finite_simple_window
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hBd : Bornology.IsBounded B) :
    ∀ᵐ p ∂(ν:Measure PlanarVagueMeasure), p.restrict B ∈ finiteSimpleConfigurations := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  let U (p : PlanarVagueMeasure) := p.restrict B
  let P n := ((crossoverCenterSpectralLaw (l n) n:Measure PlanarVagueMeasure).map U)
  let Q := (ν:Measure PlanarVagueMeasure).map U
  have hU : Measurable U := PlanarVagueMeasure.measurable_restrict hB
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure Q := hQ
  let E := finiteSimpleConfigurations
  let f := E.indicator (1:PlanarVagueMeasure→ℝ)
  have hE : MeasurableSet E := measurableSet_finiteSimpleConfigurations
  have hf : Measurable f := measurable_const.indicator hE
  have hF (p : PlanarVagueMeasure) : |f p|≤1 := by
    by_cases hp : p∈E <;> simp [f,hp]
  have hP : Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) := by
    simpa only [P,Q,id_eq] using (hν l id hl tendsto_id hA).2 hB hBd
  have h := tendsto_integral_of_tvDist_tendsto_zero P Q hP hf hF
  have hExpectation (n : ℕ) : (∫ p,f p ∂P n)=1 := by
    have hAE : ∀ᵐ p ∂P n, p ∈ E := by
      apply (ae_map_iff hU.aemeasurable hE).mpr
      exact ae_scaledBandSpectral_simple (by omega) (by positivity) 0 hB
    have hEq : f =ᵐ[P n] 1 := hAE.mono fun _ hp ↦ indicator_of_mem hp _
    let : IsProbabilityMeasure (P n) :=
      (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
    rw [integral_congr_ae hEq]
    simp
  simp only [hExpectation] at h
  have hm : (∫ p,f p ∂Q)=1 := tendsto_nhds_unique h tendsto_const_nhds
  unfold f at hm
  rw [integral_indicator_one hE] at hm
  have hμ : Q E=1 := by
    unfold Measure.real at hm
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q E),hm,ENNReal.ofReal_one]
  have hAE : ∀ᵐ p ∂Q,p∈E := by
    rw [ae_iff]
    exact (measure_compl hE (measure_ne_top Q E)).trans (by rw [hμ,measure_univ,tsub_self])
  exact (ae_map_iff hU.aemeasurable hE).mp hAE

theorem IsCrossoverCenterPointProcess.ae_simple
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure}
    (hν : IsCrossoverCenterPointProcess τ ν) :
    ∀ᵐ p ∂(ν:Measure PlanarVagueMeasure), expandedSimplePointMeasure p := by
  have h (m : ℕ) : ∀ᵐ p ∂(ν:Measure PlanarVagueMeasure),
      p.restrict (closedBall (0:ℂ) m) ∈ finiteSimpleConfigurations :=
    hν.ae_finite_simple_window hτ measurableSet_closedBall isBounded_closedBall
  exact (ae_all_iff.mpr h).mono fun p hp ↦ expandedSimplePointMeasure_of_balls p hp

end NHBandPoisson

