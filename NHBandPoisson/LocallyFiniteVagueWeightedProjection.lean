module

public import NHBandPoisson.LocallyFiniteObservation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Prod

/-! A compactly supported weight lets a vague observation discard
an otherwise noncompact coordinate continuously. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal CompactlySupported

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [LocallyCompactSpace Y]

def projectFirstCutoffDensity (w : C_c(ℝ, ℝ)) (p : Y × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (w p.2)

theorem projectFirstCutoffDensity_le_indicator (w : C_c(ℝ, ℝ)) (hOne : ∀ t, w t ≤ 1) :
    projectFirstCutoffDensity (Y := Y) w ≤ (univ ×ˢ tsupport (w : ℝ → ℝ)).indicator (1 : Y × ℝ → ℝ≥0∞) := by
  intro p
  by_cases hp : p.2 ∈ tsupport (w : ℝ → ℝ)
  · rw [indicator_of_mem (show p ∈ univ ×ˢ tsupport (w : ℝ → ℝ) from ⟨mem_univ _, hp⟩), Pi.one_apply,
      ← ENNReal.ofReal_one, projectFirstCutoffDensity]
    exact ENNReal.ofReal_le_ofReal (hOne _)
  · have hw : w p.2 = 0 := by
      by_contra hw
      exact hp (subset_tsupport _ hw)
    rw [indicator_of_notMem (show p ∉ univ ×ˢ tsupport (w : ℝ → ℝ) from fun h ↦ hp h.2),
      projectFirstCutoffDensity, hw, ENNReal.ofReal_zero]

def projectFirstWithCutoff (w : C_c(ℝ, ℝ)) (hOne : ∀ t, w t ≤ 1)
    (p : LocallyFiniteBorelObservation (Y × ℝ)) : LocallyFiniteBorelObservation Y :=
  ⟨(p.measure.withDensity (projectFirstCutoffDensity w)).map Prod.fst, by
    constructor
    intro y
    obtain ⟨K, hK, hy⟩ := exists_compact_mem_nhds y
    let C := (univ : Set Y) ×ˢ tsupport (w : ℝ → ℝ)
    have hC : MeasurableSet C := MeasurableSet.univ.prod isClosed_closure.measurableSet
    have hBound : p.measure.withDensity (projectFirstCutoffDensity w) ≤ p.measure.restrict C := by
      rw [← withDensity_indicator_one hC]
      exact withDensity_mono (ae_of_all _ (projectFirstCutoffDensity_le_indicator w hOne))
    refine ⟨K, hy, ?_⟩
    rw [Measure.map_apply measurable_fst hK.isClosed.measurableSet]
    apply (hBound _).trans_lt
    rw [Measure.restrict_apply (measurable_fst hK.isClosed.measurableSet)]
    change p.measure ((Prod.fst ⁻¹' K) ∩ C) < ∞
    rw [show (Prod.fst ⁻¹' K) ∩ C = K ×ˢ tsupport (w : ℝ → ℝ) by ext p; simp [C]]
    exact (hK.prod w.hasCompactSupport).measure_lt_top⟩

private def cutoffPullback (w : C_c(ℝ, ℝ)) (f : C_c(Y, ℝ)) : C_c(Y × ℝ, ℝ) :=
  ⟨⟨fun p ↦ f p.1 * w p.2, (f.continuous.comp continuous_fst).mul (w.continuous.comp continuous_snd)⟩, by
    apply (f.hasCompactSupport.prod w.hasCompactSupport).of_isClosed_subset isClosed_closure
    apply closure_minimal _ ((isClosed_closure).prod isClosed_closure)
    intro p hp
    refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
    · exact fun he ↦ hp (by simp [he])
    · exact fun he ↦ hp (by simp [he])⟩

theorem continuous_projectFirstWithCutoff (w : C_c(ℝ, ℝ)) (hZero : ∀ t, 0 ≤ w t) (hOne : ∀ t, w t ≤ 1) :
    Continuous (projectFirstWithCutoff (Y := Y) w hOne) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  have hEq (p : LocallyFiniteBorelObservation (Y × ℝ)) :
      testIntegral f (projectFirstWithCutoff w hOne p) = testIntegral (cutoffPullback w f) p := by
    let g (x : Y × ℝ) := (w x.2).toNNReal
    have hg : Measurable g := ((w.continuous.measurable).comp measurable_snd).real_toNNReal
    change (∫ y, f y ∂(p.measure.withDensity (projectFirstCutoffDensity w)).map Prod.fst) = _
    have hF : Measurable (fun y : Y ↦ f y) := f.continuous.measurable
    rw [integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable]
    change (∫ x, f x.1 ∂p.measure.withDensity (fun x ↦ (g x : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hg]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (g x : ℝ) * f x.1 = f x.1 * w x.2
    rw [Real.coe_toNNReal _ (hZero _), mul_comm]
  rw [show testIntegral f ∘ projectFirstWithCutoff w hOne = testIntegral (cutoffPullback w f) from funext hEq]
  exact continuous_testIntegral _

theorem projectFirstWithCutoff_measure_eq (w : C_c(ℝ, ℝ)) (hOne : ∀ t, w t ≤ 1)
    (p : LocallyFiniteBorelObservation (Y × ℝ)) (hSupport : ∀ᵐ x ∂p.measure, w x.2 = 1) :
    (projectFirstWithCutoff w hOne p).measure = p.measure.map Prod.fst := by
  change (p.measure.withDensity (projectFirstCutoffDensity w)).map Prod.fst = _
  have hEq : projectFirstCutoffDensity w =ᵐ[p.measure] 1 := hSupport.mono fun x hx ↦ by
    rw [projectFirstCutoffDensity, hx, ENNReal.ofReal_one]
    rfl
  rw [withDensity_congr_ae hEq, withDensity_one]

end NHBandPoisson.LocallyFiniteBorelObservation
