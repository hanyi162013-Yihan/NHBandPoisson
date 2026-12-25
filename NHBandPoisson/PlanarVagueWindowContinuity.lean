module

public import NHBandPoisson.PlanarVagueMeasure
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! A bounded observation window has continuous mass at each locally
finite measure that gives its frontier zero mass. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology CompactlySupported

namespace NHBandPoisson.PlanarVagueMeasure

private theorem integrable_windowIndicator (μ : Measure ℂ) {B : Set ℂ}
    (hB : MeasurableSet B) (hFin : μ B≠⊤) :
    Integrable (B.indicator (1 : ℂ→ℝ)) μ :=
  (integrable_indicator_iff hB).mpr (integrableOn_const hFin)

private theorem measureReal_le_testIntegral (μ : PlanarVagueMeasure) {K : Set ℂ}
    (hK : IsCompact K) {f : C_c(ℂ, ℝ)} (hOne : EqOn f 1 K) (hNonneg : ∀ x,0≤f x) :
    μ.measure.real K≤testIntegral f μ := by
  rw [← integral_indicator_one hK.measurableSet]
  apply integral_mono (integrable_windowIndicator μ.measure hK.measurableSet hK.measure_lt_top.ne) f.integrable
  intro x
  by_cases hx : x∈K
  · rw [Set.indicator_of_mem hx,hOne hx]
  · rw [Set.indicator_of_notMem hx]
    exact hNonneg x

private theorem testIntegral_le_measureReal (μ : PlanarVagueMeasure) {U : Set ℂ}
    (hU : MeasurableSet U) (hFin : μ.measure U≠⊤) {f : C_c(ℂ, ℝ)}
    (hSupport : tsupport f⊆U) (hLe : ∀ x,f x≤1) :
    testIntegral f μ≤μ.measure.real U := by
  rw [← integral_indicator_one hU]
  apply integral_mono f.integrable (integrable_windowIndicator μ.measure hU hFin)
  intro x
  by_cases hx : x∈U
  · rw [Set.indicator_of_mem hx]
    exact hLe x
  · rw [Set.indicator_of_notMem hx]
    have hz : f x=0 := Function.notMem_support.mp
      (fun hx₀ ↦ hx (hSupport (subset_tsupport _ hx₀)))
    exact hz.le

theorem continuousAt_windowMass {B : Set ℂ} (hB : MeasurableSet B)
    (hCompact : IsCompact (closure B)) {μ : PlanarVagueMeasure}
    (hFront : μ.measure (frontier B)=0) :
    ContinuousAt (fun η : PlanarVagueMeasure ↦ η.measure.real B) μ := by
  let ν := μ.measure
  have hCompFin : ν (closure B)≠⊤ := hCompact.measure_lt_top.ne
  have hFin : ν B≠⊤ := ne_top_of_le_ne_top hCompFin (measure_mono subset_closure)
  have hIntFin : ν (interior B)≠⊤ := ne_top_of_le_ne_top hFin (measure_mono interior_subset)
  have hAE : ∀ᵐ x ∂ν,x∉frontier B := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hFront
  have hOutside (x : ℂ) (hx : x∉frontier B) : x∈closure B → x∈interior B :=
    fun hc ↦ by by_contra hn; exact hx ⟨hc,hn⟩
  have hIEq : ν (interior B)=ν B := measure_congr (hAE.mono fun x hx ↦
    propext ⟨fun hb ↦ interior_subset hb,fun hb ↦ hOutside x hx (subset_closure hb)⟩)
  have hCEq : ν (closure B)=ν B := measure_congr (hAE.mono fun x hx ↦
    propext ⟨fun hc ↦ interior_subset (hOutside x hx hc),fun hb ↦ subset_closure hb⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r : ℝ≥0∞ := ENNReal.ofReal (ε/2)
  have hr₀ : r≠0 := (ENNReal.ofReal_pos.mpr (by positivity : 0<ε/2)).ne'
  have hr₁ : r≠⊤ := ENNReal.ofReal_ne_top
  have hr : r.toReal=ε/2 := ENNReal.toReal_ofReal (by positivity)
  obtain ⟨K,hKB,hK,hKMass⟩ := isOpen_interior.measurableSet.exists_isCompact_lt_add hIntFin hr₀
  obtain ⟨U,hBU,hU,hUMass⟩ := hCompact.exists_isOpen_lt_add (μ:=ν) hr₀
  have hUFin : ν U≠⊤ := (hUMass.trans (ENNReal.add_lt_top.mpr
    ⟨hCompFin.lt_top,hr₁.lt_top⟩)).ne
  have hKFin : ν K≠⊤ := hK.measure_lt_top.ne
  obtain ⟨f,hfOne,hfC,hfS,hfBound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_interior hKB
  obtain ⟨g,hgOne,hgC,hgS,hgBound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hCompact hU hBU
  let l : C_c(ℂ, ℝ) := ⟨f,hfC⟩
  let u : C_c(ℂ, ℝ) := ⟨g,hgC⟩
  have hl (η : PlanarVagueMeasure) : testIntegral l η≤η.measure.real B :=
    testIntegral_le_measureReal η hB (ne_top_of_le_ne_top hCompact.measure_lt_top.ne
      (measure_mono subset_closure)) (hfS.trans interior_subset) (fun x ↦ (hfBound x).2)
  have hu (η : PlanarVagueMeasure) : η.measure.real B≤testIntegral u η :=
    (measureReal_mono subset_closure hCompact.measure_lt_top.ne).trans
      (measureReal_le_testIntegral η hCompact hgOne (fun x ↦ (hgBound x).1))
  have hLower : ν.real B<testIntegral l μ+ε/2 := by
    have hKMass' := (ENNReal.toReal_lt_toReal hIntFin (ENNReal.add_ne_top.mpr ⟨hKFin,hr₁⟩)).mpr hKMass
    rw [hIEq,ENNReal.toReal_add hKFin hr₁,hr] at hKMass'
    exact hKMass'.trans_le (add_le_add_left (measureReal_le_testIntegral μ hK hfOne
      (fun x ↦ (hfBound x).1)) _)
  have hUpper : testIntegral u μ<ν.real B+ε/2 := by
    have hUMass' := (ENNReal.toReal_lt_toReal hUFin (ENNReal.add_ne_top.mpr ⟨hCompFin,hr₁⟩)).mpr hUMass
    rw [ENNReal.toReal_add hCompFin hr₁,hr,hCEq] at hUMass'
    exact (testIntegral_le_measureReal μ hU.measurableSet hUFin hgS (fun x ↦ (hgBound x).2)).trans_lt hUMass'
  have hlNear : ∀ᶠ η in 𝓝 μ,dist (testIntegral l η) (testIntegral l μ)<ε/2 :=
    Metric.tendsto_nhds.mp (continuous_testIntegral l).continuousAt (ε/2) (by positivity)
  have huNear : ∀ᶠ η in 𝓝 μ,dist (testIntegral u η) (testIntegral u μ)<ε/2 :=
    Metric.tendsto_nhds.mp (continuous_testIntegral u).continuousAt (ε/2) (by positivity)
  filter_upwards [hlNear,huNear] with η hlη huη
  rw [Real.dist_eq,abs_lt] at hlη huη ⊢
  change -ε<η.measure.real B-ν.real B ∧ η.measure.real B-ν.real B<ε
  constructor <;> linarith [hl η,hu η]

theorem upperSemicontinuous_compactWindowMass {K : Set ℂ} (hK : IsCompact K) :
    UpperSemicontinuous (fun μ : PlanarVagueMeasure ↦ μ.measure.real K) := by
  intro μ a ha
  let r := ENNReal.ofReal (a-μ.measure.real K)
  have hr : r≠0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne'
  have hrTop : r≠⊤ := ENNReal.ofReal_ne_top
  have hKFin : μ.measure K≠⊤ := hK.measure_lt_top.ne
  obtain ⟨U,hKU,hU,hMass⟩ := hK.exists_isOpen_lt_add (μ:=μ.measure) hr
  have hUFin : μ.measure U≠⊤ :=
    (hMass.trans (ENNReal.add_lt_top.mpr ⟨hKFin.lt_top,hrTop.lt_top⟩)).ne
  have hMass' := (ENNReal.toReal_lt_toReal hUFin (ENNReal.add_ne_top.mpr ⟨hKFin,hrTop⟩)).mpr hMass
  rw [ENNReal.toReal_add hKFin hrTop,show r.toReal=a-μ.measure.real K from ENNReal.toReal_ofReal (sub_nonneg.mpr ha.le)] at hMass'
  obtain ⟨f,hfOne,hfC,hfS,hfBound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let F : C_c(ℂ, ℝ) := ⟨f,hfC⟩
  have hFA : testIntegral F μ<a := by
    have he := testIntegral_le_measureReal μ hU.measurableSet hUFin (f := F) hfS (fun x ↦ (hfBound x).2)
    change μ.measure.real U<μ.measure.real K+(a-μ.measure.real K) at hMass'
    linarith
  have hNear : ∀ᶠ η in 𝓝 μ,testIntegral F η<a :=
    (continuous_testIntegral F).continuousAt.eventually (isOpen_Iio.mem_nhds hFA)
  exact hNear.mono fun η hη ↦
    (measureReal_le_testIntegral η hK (f := F) hfOne (fun x ↦ (hfBound x).1)).trans_lt hη

theorem measurable_compactWindowMass {K : Set ℂ} (hK : IsCompact K) :
    Measurable (fun μ : PlanarVagueMeasure ↦ μ.measure.real K) :=
  (upperSemicontinuous_compactWindowMass hK).measurable

end NHBandPoisson.PlanarVagueMeasure
