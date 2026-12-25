module

public import PeriodicBands.TwoSidedOriginalLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Sub

/-! # Equal-mass separated components extracted from the original law

The two conditional laws are supported on fixed bounded intervals of opposite
sign. Equal positive multiples of them form a submeasure of the original
law. This is the measure decomposition behind the selector argument in C.4.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem scaled_cond_le_restrict (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Set ℝ)
    {p : ENNReal} (hp : p ≤ μ s) (hs0 : μ s ≠ 0) : p • μ[|s] ≤ μ.restrict s := by
  have hScalar : p * (μ s)⁻¹ ≤ 1 := by
    calc
      _ ≤ μ s * (μ s)⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel hs0 (measure_ne_top μ s)
  intro u
  simp only [ProbabilityTheory.cond, smul_smul, Measure.smul_apply, smul_eq_mul]
  exact (mul_le_mul_left hScalar ((μ.restrict s) u)).trans_eq (one_mul _)

def equalMassComponent (μ : Measure ℝ) (s t : Set ℝ) (p : ENNReal) : Measure ℝ :=
  p • μ[|s] + p • μ[|t]

theorem equalMassComponent_le (μ : Measure ℝ) [IsFiniteMeasure μ] {s t : Set ℝ}
    (ht : MeasurableSet t) (hst : Disjoint s t) {p : ENNReal}
    (hps : p ≤ μ s) (hpt : p ≤ μ t) (hs0 : μ s ≠ 0) (ht0 : μ t ≠ 0) :
    equalMassComponent μ s t p ≤ μ := by
  calc
    _ ≤ μ.restrict s + μ.restrict t :=
      add_le_add (scaled_cond_le_restrict μ s hps hs0) (scaled_cond_le_restrict μ t hpt ht0)
    _ = μ.restrict (s ∪ t) := (Measure.restrict_union hst ht).symm
    _ ≤ μ := Measure.restrict_le_self

theorem equalMassComponent_mass (μ : Measure ℝ) [IsFiniteMeasure μ] {s t : Set ℝ}
    (hs0 : μ s ≠ 0) (ht0 : μ t ≠ 0) (p : ENNReal) :
    equalMassComponent μ s t p univ = 2 * p := by
  letI := cond_isProbabilityMeasure hs0
  letI := cond_isProbabilityMeasure ht0
  simp [equalMassComponent, Measure.add_apply, Measure.smul_apply, two_mul]

theorem conditional_component_supported (μ : Measure ℝ) [IsFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) : μ[|s] sᶜ = 0 := by
  rw [cond_apply hs]
  simp

theorem RealEntryLaw.separated_equal_mass_components (L : RealEntryLaw) :
    ∃ ap bp an bn : ℝ, ∃ p : ENNReal,
      0 < ap ∧ ap ≤ bp ∧ an ≤ bn ∧ bn < 0 ∧ 0 < p ∧ p ≤ 1 / 4 ∧
      IsProbabilityMeasure L.law[|Icc ap bp] ∧ IsProbabilityMeasure L.law[|Icc an bn] ∧
      equalMassComponent L.law (Icc ap bp) (Icc an bn) p ≤ L.law ∧
      equalMassComponent L.law (Icc ap bp) (Icc an bn) p univ = 2 * p := by
  obtain ⟨ap, bp, an, bn, hap, habp, habn, hbn, hp, hn⟩ := L.two_sided_compact_intervals
  let p : ENNReal := min (L.law (Icc ap bp)) (L.law (Icc an bn)) / 4
  have hp0 : 0 < p := ENNReal.div_pos (ne_of_gt (lt_min hp hn)) (by norm_num)
  have hMin : min (L.law (Icc ap bp)) (L.law (Icc an bn)) ≤ 1 :=
    (min_le_left _ _).trans prob_le_one
  have hpBound : p ≤ 1 / 4 := by
    dsimp only [p]
    exact ENNReal.div_le_div_right hMin 4
  have hps : p ≤ L.law (Icc ap bp) := by
    have hDiv : p ≤ min (L.law (Icc ap bp)) (L.law (Icc an bn)) := by
      dsimp only [p]
      calc
        _ ≤ min (L.law (Icc ap bp)) (L.law (Icc an bn)) / 1 :=
          ENNReal.div_le_div_left (by norm_num) _
        _ = _ := by simp
    exact hDiv.trans (min_le_left _ _)
  have hpt : p ≤ L.law (Icc an bn) := by
    have hDiv : p ≤ min (L.law (Icc ap bp)) (L.law (Icc an bn)) := by
      dsimp only [p]
      calc
        _ ≤ min (L.law (Icc ap bp)) (L.law (Icc an bn)) / 1 :=
          ENNReal.div_le_div_left (by norm_num) _
        _ = _ := by simp
    exact hDiv.trans (min_le_right _ _)
  have hDis : Disjoint (Icc ap bp) (Icc an bn) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.1, hy.2]
  exact ⟨ap, bp, an, bn, p, hap, habp, habn, hbn, hp0, hpBound,
    cond_isProbabilityMeasure hp.ne', cond_isProbabilityMeasure hn.ne',
    equalMassComponent_le L.law measurableSet_Icc hDis hps hpt hp.ne' hn.ne',
    equalMassComponent_mass L.law hp.ne' hn.ne' p⟩

end PeriodicBands
