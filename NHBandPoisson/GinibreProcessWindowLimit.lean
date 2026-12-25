module

public import NHBandPoisson.FiniteGinibreProcessLaw
public import NHBandPoisson.PlanarVagueWeightedShift
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A vague limit of finite Ginibre laws inherits total variation convergence
of the restrictions to every bounded Borel window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem eventually_variation_of_weakLimit {μ : ℕ → ProbabilityMeasure PlanarVagueMeasure}
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hW : Tendsto μ atTop (𝓝 ν))
    (hC : ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
        |(μ q.1 : Measure _).real E - (μ q.2 : Measure _).real E| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
      |(μ n : Measure _).real E - (ν : Measure _).real E| < ε := by
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc := hC δ hδ
  rw [prod_atTop_atTop_eq] at hc
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp hc
  filter_upwards [eventually_ge_atTop N] with n hn E hE
  have hCompare (S : Set PlanarVagueMeasure) :
      (ν : Measure _).real S ≤ (μ n : Measure _).real S + 2*δ := by
    obtain ⟨U,hSU,hU,hClose⟩ := S.exists_isOpen_lt_add
      (measure_ne_top (μ n : Measure _) S) (ENNReal.ofReal_pos.mpr hδ).ne'
    have hL : (ν : Measure _) U ≤ (μ n : Measure _) U + ENNReal.ofReal δ := by
      apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hW hU).trans
      apply liminf_le_of_frequently_le'
      apply (eventually_ge_atTop N).frequently.mono
      intro m hm
      have h := (abs_lt.mp (hN n m hn hm U hU.measurableSet)).1.le
      have he : (μ m : Measure _).real U ≤ (μ n : Measure _).real U + δ := by linarith
      have hh := ENNReal.ofReal_le_ofReal he
      simp only [measureReal_def] at hh
      rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
        ENNReal.ofReal_toReal (measure_ne_top (μ m : Measure _) U),
        ENNReal.ofReal_toReal (measure_ne_top (μ n : Measure _) U)] at hh
    have hLR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top (μ n : Measure _) U,ENNReal.ofReal_ne_top⟩) hL
    have hCloseR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top (μ n : Measure _) S,ENNReal.ofReal_ne_top⟩) hClose.le
    rw [ENNReal.toReal_add (measure_ne_top _ U) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le]
      at hLR
    rw [ENNReal.toReal_add (measure_ne_top _ S) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le]
      at hCloseR
    have hp := measureReal_mono (μ := (ν : Measure _)) hSU (measure_ne_top _ U)
    unfold Measure.real at *
    linarith only [hp,hLR,hCloseR]
  have h₁ := hCompare E
  have h₂ := hCompare Eᶜ
  rw [measureReal_compl hE,measureReal_compl hE,probReal_univ,probReal_univ] at h₂
  apply abs_lt.mpr
  dsimp [δ] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,hε]

theorem weightedCutoff_comp_restrict (χ : PlanarLaplaceTest) {D : Set ℂ}
    (hD : MeasurableSet D) (h₀ : ∀ z ∉ D, χ.val z = 0) (p : PlanarVagueMeasure) :
    p.weightedShift χ 0 = (p.restrict D).weightedShift χ 0 := by
  apply PlanarVagueMeasure.ext_measure
  rw [PlanarVagueMeasure.measure_weightedShift,PlanarVagueMeasure.measure_weightedShift]
  congr 1
  change p.measure.withDensity _ = (p.measure.restrict D).withDensity _
  rw [← withDensity_indicator hD]
  congr 1
  funext z
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz,h₀ z hz,ENNReal.ofReal_zero]

theorem restrict_weightedCutoff (χ : PlanarLaplaceTest) {B : Set ℂ}
    (hB : MeasurableSet B) (h₁ : ∀ z ∈ B, χ.val z = 1) (p : PlanarVagueMeasure) :
    (p.weightedShift χ 0).restrict B = p.restrict B := by
  apply PlanarVagueMeasure.ext_measure
  change ((p.weightedShift χ 0).measure).restrict B = p.measure.restrict B
  rw [PlanarVagueMeasure.measure_weightedShift,
    show (fun z : ℂ ↦ z - 0) = id from funext sub_zero,Measure.map_id,restrict_withDensity hB]
  have h : (fun z ↦ ENNReal.ofReal (χ.val z)) =ᵐ[p.measure.restrict B] 1 :=
    (ae_restrict_mem hB).mono fun z hz ↦ by simp [h₁ z hz]
  rw [withDensity_congr_ae h,withDensity_one]

theorem eventually_finiteGinibreRestriction_variation_of_tendsto
    {G : ProbabilityMeasure PlanarVagueMeasure} {u : ℕ → ℕ} (hu : StrictMono u)
    (hG : Tendsto (finiteGinibreProcessLaw ∘ u) atTop (𝓝 G))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
      |((finiteGinibreProcessLaw (u n) : Measure _).map (fun p : PlanarVagueMeasure ↦ p.restrict B)).real E -
        ((G : Measure _).map (fun p : PlanarVagueMeasure ↦ p.restrict B)).real E| < ε := by
  obtain ⟨R,hR⟩ := hBound.subset_closedBall (0:ℂ)
  obtain ⟨m,hm⟩ := exists_nat_ge R
  let χ : PlanarLaplaceTest := ⟨planarRadiusCutoff m,fun z ↦ (planarRadiusCutoffValue_bounds m z).1⟩
  let W := fun p : PlanarVagueMeasure ↦ p.weightedShift χ 0
  let D := closedBall (0:ℂ) ((m : ℝ)+1)
  have hD : MeasurableSet D := measurableSet_closedBall
  have hDfinite : (volume : Measure ℂ) D ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hχ₀ : ∀ z ∉ D, χ.val z = 0 := fun _ hz ↦ planarRadiusCutoffValue_eq_zero m hz
  have hχ₁ : ∀ z ∈ B, χ.val z = 1 := fun z hz ↦
    planarRadiusCutoffValue_eq_one m (closedBall_subset_closedBall hm (hR hz))
  have hW : Continuous W := PlanarVagueMeasure.continuous_weightedShift χ 0
  let μ (n : ℕ) := (finiteGinibreProcessLaw (u n)).map W
  let ν := G.map W
  have hLimit : Tendsto μ atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hG hW
  have hMaps (n : ℕ) : (μ n : Measure _) =
      ((finiteGinibreWindowStateLaw (u n) D).map FinitePlanarPoisson.configuration).map W := by
    rw [← map_finiteGinibreProcessLaw_restrict (u n) hD,Measure.map_map hW.measurable
      (PlanarVagueMeasure.measurable_restrict hD)]
    change (finiteGinibreProcessLaw (u n) : Measure _).map W = _
    congr 1
    exact funext (weightedCutoff_comp_restrict χ hD hχ₀)
  have hCa (η : ℝ) (hη : 0 < η) : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
        |(μ q.1 : Measure _).real E - (μ q.2 : Measure _).real E| < η := by
    have ha := (hu.tendsto_atTop.prodMap hu.tendsto_atTop).eventually
      (eventually_finiteGinibreWindowTests_cauchy hD hDfinite hη)
    filter_upwards [ha] with q hq E hE
    let f := (W ⁻¹' E).indicator (1 : PlanarVagueMeasure → ℝ)
    have hS : MeasurableSet (W ⁻¹' E) := hW.measurable hE
    have hf : Measurable f := measurable_const.indicator hS
    have hf₀ (p : PlanarVagueMeasure) : 0 ≤ f p ∧ f p ≤ 1 := by
      by_cases hp : p ∈ W ⁻¹' E <;> simp [f,hp]
    simp only [hMaps,measureReal_def,Measure.map_apply hW.measurable hE]
    change |((finiteGinibreWindowStateLaw (u q.1) D).map FinitePlanarPoisson.configuration).real
      (W ⁻¹' E) - ((finiteGinibreWindowStateLaw (u q.2) D).map FinitePlanarPoisson.configuration).real
      (W ⁻¹' E)| < η
    rw [← integral_indicator_one hS,← integral_indicator_one hS]
    exact hq f hf hf₀ |> fun h ↦ by
      simpa only [Prod.map_fst,Prod.map_snd,f,← integral_map
        FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable
        hf.aestronglyMeasurable] using h
  filter_upwards [eventually_variation_of_weakLimit hLimit hCa hε] with n hn E hE
  let T := fun p : PlanarVagueMeasure ↦ p.restrict B
  have hT : Measurable T := PlanarVagueMeasure.measurable_restrict hB
  have hTW : T ∘ W = T := funext (restrict_weightedCutoff χ hB hχ₁)
  have h (P : ProbabilityMeasure PlanarVagueMeasure) :
      ((P.map W : ProbabilityMeasure PlanarVagueMeasure) : Measure _).real (T ⁻¹' E) =
        ((P : Measure _).map T).real E := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.real,Measure.real,Measure.map_apply hW.measurable
      (hT hE),Measure.map_apply hT hE,← preimage_comp,hTW]
  simpa only [μ,ν, h] using hn (T ⁻¹' E) (hT hE)

end NHBandPoisson
