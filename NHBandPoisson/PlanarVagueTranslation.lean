module

public import NHBandPoisson.PlanarVagueProperMap
public import NHBandPoisson.PlanarVagueSecondCountable
public import NHBandPoisson.LocallyFiniteVagueMovingMap
public import NHBandPoisson.PlanarPoissonLaw
public import NHBandPoisson.PoissonMatchingVagueConvergence
public import NHBandPoisson.WeakObservationLawStability

/-! A translation acts on the full vague configuration, and a moving
translation preserves vague convergence when its offset converges. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology CompactlySupported

namespace NHBandPoisson.PlanarVagueMeasure

def translate (a : ℂ) (p : PlanarVagueMeasure) : PlanarVagueMeasure :=
  mapProper ((Homeomorph.subRight a).isProperMap) p

theorem continuous_translate_fixed (a : ℂ) : Continuous (translate a) :=
  continuous_mapProper ((Homeomorph.subRight a).isProperMap)

theorem translate_ofFinite (a : ℂ) {I : Type*} [Fintype I] (x : I → ℂ) :
    translate a (ofFinite x) = ofFinite (fun i ↦ x i - a) :=
  mapProper_ofFinite ((Homeomorph.subRight a).isProperMap) x

theorem tendsto_translate {a : ℂ} {d : ℕ → ℂ} (hD : Tendsto d atTop (𝓝 a))
    {p : ℕ → PlanarVagueMeasure} {q : PlanarVagueMeasure} (hP : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n ↦ translate (d n) (p n)) atTop (𝓝 (translate a q)) := by
  let F (p : ℂ × ℂ) := p.2 - p.1
  let G (p : ℂ × ℂ) := p.2 + p.1
  let J (p : PlanarVagueMeasure) : LocallyFiniteBorelObservation ℂ := ⟨p.measure, p.locallyFinite⟩
  have hF : Continuous F := continuous_snd.sub continuous_fst
  have hG : Continuous G := continuous_snd.add continuous_fst
  have hInv (d z : ℂ) : G (d, F (d, z)) = z := sub_add_cancel z d
  have hProp (d : ℂ) : IsProperMap (fun x ↦ F (d, x)) := (Homeomorph.subRight d).isProperMap
  have hJ : Tendsto (fun n ↦ J (p n)) atTop (𝓝 (J q)) := by
    apply LocallyFiniteBorelObservation.tendsto_iff_testIntegral.mpr
    intro f
    exact tendsto_iff_testIntegral.mp hP f
  have h := LocallyFiniteBorelObservation.tendsto_mapProper_family F G hF hG hInv hProp hD hJ
  apply tendsto_iff_testIntegral.mpr
  intro f
  exact LocallyFiniteBorelObservation.tendsto_iff_testIntegral.mp h f

end NHBandPoisson.PlanarVagueMeasure

namespace NHBandPoisson

open PlanarVagueMeasure

set_option maxHeartbeats 5800000 in
theorem unitPlanarPoissonLaw_mapProper_of_measurePreserving {T : ℂ → ℂ}
    (hP : IsProperMap T) (hMP : MeasurePreserving T volume volume) :
    unitPlanarPoissonLaw.map (mapProper hP) = unitPlanarPoissonLaw := by
  let U := mapProper hP
  let μ := unitPlanarPoissonLaw
  have hU : Continuous U := continuous_mapProper hP
  apply probabilityMeasure_eq_of_laplace_of_innerRegular
  · exact innerRegular_probabilityMeasure_map_continuous μ hU unitPlanarPoissonLaw_innerRegular
  · exact unitPlanarPoissonLaw_innerRegular
  intro f
  let g : PlanarLaplaceTest := ⟨properMapVagueTest hP f.val, fun z ↦ f.property (T z)⟩
  have hΦ : Continuous (fun p : PlanarVagueMeasure ↦ (laplace p f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  change (∫ p, (laplace p f : ℝ) ∂((μ : Measure PlanarVagueMeasure).map U)) =
    ∫ p, (laplace p f : ℝ) ∂μ
  rw [integral_map hU.measurable.aemeasurable hΦ.measurable.aestronglyMeasurable]
  have hL (p : PlanarVagueMeasure) : (laplace (U p) f : ℝ) = laplace p g := by
    change Real.exp (-testIntegral f.val (U p)) = Real.exp (-testIntegral g.val p)
    rw [show testIntegral f.val (U p) = testIntegral g.val p from testIntegral_mapProper hP f.val p]
  simp_rw [hL]
  rw [integral_unitPlanarPoissonLaw_laplace, integral_unitPlanarPoissonLaw_laplace, unitPlanarPoissonLaplace,
    unitPlanarPoissonLaplace]
  congr 2
  have hH : Measurable (fun z ↦ 1 - Real.exp (-f.val z)) :=
    measurable_const.sub f.val.continuous.measurable.neg.exp
  let H (z : ℂ) := 1 - Real.exp (-f.val z)
  change (∫ z, H (T z) ∂volume) = ∫ z, H z ∂volume
  rw [← integral_map hMP.aemeasurable (show Measurable H from hH).aestronglyMeasurable, hMP.map_eq]

theorem unitPlanarPoissonLaw_map_translate (a : ℂ) :
    unitPlanarPoissonLaw.map (PlanarVagueMeasure.translate a) = unitPlanarPoissonLaw := by
  let T (z : ℂ) := z - a
  have hT : MeasurePreserving T volume volume := by
    refine ⟨measurable_id.sub_const a, ?_⟩
    simpa only [T, sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℂ) (-a)
  exact unitPlanarPoissonLaw_mapProper_of_measurePreserving ((Homeomorph.subRight a).isProperMap) hT

end NHBandPoisson
