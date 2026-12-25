module

public import NHBandPoisson.PlanarPolarProductMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Prod

/-! Changing the second positive radius to the first plus a scaled
positive gap has the scalar Jacobian of that gap. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def polarPairPositiveRadii : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) ×ˢ (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)

def polarPairIncreasingRadii : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  polarPairPositiveRadii ∩ {p | p.1.1 < p.2.1}

def polarPairGapRescale (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (p.1, (p.1.1 + r*p.2.1, p.2.2))

theorem measurableSet_polarPairPositiveRadii : MeasurableSet polarPairPositiveRadii :=
  (measurableSet_Ioi.prod measurableSet_Ioo).prod (measurableSet_Ioi.prod measurableSet_Ioo)

theorem restrict_volume_polarPairPositiveRadii :
    (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii =
      (((volume : Measure ℝ).restrict (Ioi 0)).prod polarAngleMeasure).prod
        (((volume : Measure ℝ).restrict (Ioi 0)).prod polarAngleMeasure) := by
  simp only [polarAngleMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod, polarPairPositiveRadii]

theorem measurableSet_polarPairIncreasingRadii : MeasurableSet polarPairIncreasingRadii :=
  measurableSet_polarPairPositiveRadii.inter
    (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))

theorem measurable_polarPairGapRescale (r : ℝ) : Measurable (polarPairGapRescale r) := by
  unfold polarPairGapRescale
  fun_prop

set_option maxHeartbeats 7500000 in
theorem map_volume_polarPairGapRescale {r : ℝ} (hr : 0 < r) :
    (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).map (polarPairGapRescale r) =
      ENNReal.ofReal r⁻¹ • volume := by
  let S (p : (ℝ × ℝ) × (ℝ × ℝ)) := (p.1, (r*p.2.1, p.2.2))
  let T (p : (ℝ × ℝ) × (ℝ × ℝ)) := (p.1, p.2 + (p.1.1, 0))
  let c := ENNReal.ofReal r⁻¹
  have hS : Measurable S := by unfold S; fun_prop
  have hT : MeasurePreserving T (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) volume := by
    rw [Measure.volume_eq_prod]
    let g (p q : ℝ × ℝ) := q + (p.1, 0)
    have hG : Measurable (uncurry g) := by unfold uncurry g; fun_prop
    exact (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product hG
      (ae_of_all _ fun p ↦ map_add_right_eq_self (volume : Measure (ℝ × ℝ)) (p.1, 0))
  have hScale : (volume : Measure ℝ).map (r*·) = c • volume := by
    rw [show (r*·) = fun x : ℝ ↦ r • x from rfl, Measure.map_addHaar_smul volume hr.ne',
      Module.finrank_self, pow_one, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  have hMul : Measurable (fun x : ℝ ↦ r*x) := measurable_const.mul measurable_id
  have hScalePair : (volume : Measure (ℝ × ℝ)).map (Prod.map (r*·) id) = c • volume := by
    simp only [Measure.volume_eq_prod]
    rw [← Measure.map_prod_map _ _ hMul measurable_id,
      Measure.map_id, hScale, Measure.prod_smul_left]
  have hScaleS : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).map S = c • volume := by
    rw [show S = Prod.map id (Prod.map (r*·) id) from rfl, Measure.volume_eq_prod,
      ← Measure.map_prod_map _ _ measurable_id (hMul.prodMap measurable_id),
      Measure.map_id, hScalePair, Measure.prod_smul_right]
  have hEq : polarPairGapRescale r = T ∘ S := by
    funext p
    change (p.1, (p.1.1 + r*p.2.1, p.2.2)) = (p.1, (r*p.2.1 + p.1.1, p.2.2 + 0))
    rw [add_zero, add_comm p.1.1]
  rw [hEq, ← Measure.map_map hT.measurable hS, hScaleS, Measure.map_smul _ hT.aemeasurable, hT.map_eq]

theorem preimage_polarPairGapRescale_increasingRadii {r : ℝ} (hr : 0 < r) :
    polarPairGapRescale r ⁻¹' polarPairIncreasingRadii = polarPairPositiveRadii := by
  ext p
  change (((0 < p.1.1 ∧ p.1.2 ∈ Ioo (-Real.pi) Real.pi) ∧
      (0 < p.1.1+r*p.2.1 ∧ p.2.2 ∈ Ioo (-Real.pi) Real.pi)) ∧ p.1.1 < p.1.1+r*p.2.1) ↔
    (0 < p.1.1 ∧ p.1.2 ∈ Ioo (-Real.pi) Real.pi) ∧
      (0 < p.2.1 ∧ p.2.2 ∈ Ioo (-Real.pi) Real.pi)
  constructor
  · rintro ⟨⟨h₁, _, h₂⟩, hlt⟩
    exact ⟨h₁, (mul_pos_iff_of_pos_left hr).mp (lt_add_iff_pos_right _ |>.mp hlt), h₂⟩
  · rintro ⟨h₁, h₂, hφ⟩
    have hp : 0 < r*p.2.1 := mul_pos hr h₂
    exact ⟨⟨h₁, add_pos h₁.1 hp, hφ⟩, lt_add_of_pos_right _ hp⟩

theorem map_restrict_volume_polarPairGapRescale {r : ℝ} (hr : 0 < r) :
    ((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii).map (polarPairGapRescale r) =
      ENNReal.ofReal r⁻¹ • (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairIncreasingRadii := by
  rw [← preimage_polarPairGapRescale_increasingRadii hr,
    ← Measure.restrict_map (measurable_polarPairGapRescale r) measurableSet_polarPairIncreasingRadii,
    map_volume_polarPairGapRescale hr, Measure.restrict_smul]

end NHBandPoisson
