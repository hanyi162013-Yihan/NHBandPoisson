module

public import NHBandPoisson.PoissonCenteredSwitchSeparation
public import NHBandPoisson.PoissonCenteredSwitchMarkProbability

/-! Counts of centered switches with a prescribed Borel mark have
stationary unit-interval laws and mean given by the mark intensity. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def poissonCenteredMarkCount (T : Set ℝ) (B : Set (ℂ × ℂ)) (p : State) : ℝ≥0∞ :=
  poissonCenteredLineSwitchMeasure p (T ×ˢ B)

theorem measurable_poissonCenteredMarkCount {T : Set ℝ} (hT : MeasurableSet T)
    {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    Measurable (poissonCenteredMarkCount T B) :=
  (Measure.measurable_coe (hT.prod hB)).comp measurable_poissonCenteredLineSwitchMeasure

theorem poissonLocalCenteredSwitchMeasure_prod_eq (a r : ℝ) {B : Set (ℂ × ℂ)}
    (hB : MeasurableSet B) (p : State) :
    poissonLocalCenteredSwitchMeasure a r p (univ ×ˢ B) = poissonCenteredMarkCount (Ioo a (a+r)) B p := by
  rw [poissonLocalCenteredSwitchMeasure,poissonCenteredMarkCount,
    Measure.restrict_apply (MeasurableSet.univ.prod hB)]
  congr 1
  ext q
  simp only [mem_inter_iff,mem_prod,mem_univ,true_and,mem_preimage,and_comm]

theorem poissonCenteredMarkCount_Ioo_eq_nat {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop) (a b : ℝ)
    {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    ∃ k : ℕ, poissonCenteredMarkCount (Ioo a b) B p = k := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max |a| |b|)
  have hF := finite_centeredLineSwitchMarks_time_Icc hP n
  have hT : Ioo a b ⊆ Icc (-(n:ℝ)) n := by
    intro t ht
    have ha := abs_lt.mp ((le_max_left |a| |b|).trans_lt hn)
    have hb := abs_lt.mp ((le_max_right |a| |b|).trans_lt hn)
    exact ⟨ha.1.le.trans ht.1.le,ht.2.le.trans hb.2.le⟩
  have hFin : (Ioo a b ×ˢ B ∩ centeredLineSwitchMarks (radialSpectralPoint p)).Finite :=
    hF.subset (inter_subset_inter_left _ ((prod_subset_preimage_fst _ _).trans (preimage_mono hT)))
  refine ⟨hFin.toFinset.card,?_⟩
  rw [poissonCenteredMarkCount,poissonCenteredLineSwitchMeasure,centeredLineSwitchCountingMeasure,
    Measure.restrict_apply (measurableSet_Ioo.prod hB),Measure.count_apply_finite _ hFin]

theorem map_law_poissonCenteredMarkCount_Ioo_translate (a r : ℝ) {B : Set (ℂ × ℂ)}
    (hB : MeasurableSet B) :
    law.map (poissonCenteredMarkCount (Ioo a (a+r)) B) =
      law.map (poissonCenteredMarkCount (Ioo 0 r) B) := by
  let F (M : Measure SegmentSwitchMark) := M (Ioo 0 r ×ˢ B)
  let G (M : Measure SegmentSwitchMark) := M.map (translateCenteredSwitchMark a)
  have hF : Measurable F := Measure.measurable_coe (measurableSet_Ioo.prod hB)
  have hG : Measurable G := Measure.measurable_map _ (continuous_translateCenteredSwitchMark a).measurable
  have he : poissonCenteredMarkCount (Ioo a (a+r)) B = F ∘ G ∘ poissonCenteredLineSwitchMeasure := by
    funext p
    change poissonCenteredLineSwitchMeasure p (Ioo a (a+r) ×ˢ B) = (G (poissonCenteredLineSwitchMeasure p)) _
    rw [show G (poissonCenteredLineSwitchMeasure p) =
        (poissonCenteredLineSwitchMeasure p).map (translateCenteredSwitchMark a) from rfl,
      Measure.map_apply (continuous_translateCenteredSwitchMark a).measurable (measurableSet_Ioo.prod hB)]
    congr 1
    ext q
    change (a < q.1 ∧ q.1 < a+r) ∧ q.2 ∈ B ↔ (0 < q.1-a ∧ q.1-a < r) ∧ q.2 ∈ B
    apply and_congr_left'
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he,← Measure.map_map hF (hG.comp measurable_poissonCenteredLineSwitchMeasure),
    ← Measure.map_map hG measurable_poissonCenteredLineSwitchMeasure]
  rw [show (law.map poissonCenteredLineSwitchMeasure).map G = law.map poissonCenteredLineSwitchMeasure
    from map_law_translatePoissonCenteredLineSwitchMeasure a,Measure.map_map hF measurable_poissonCenteredLineSwitchMeasure]
  rfl

def poissonUnitCenteredMarkCount (a : ℝ) (B : Set (ℂ × ℂ)) (p : State) : ℕ :=
  ⌊(poissonCenteredMarkCount (Ioo a (a+1)) B p).toReal⌋₊

theorem measurable_poissonUnitCenteredMarkCount (a : ℝ) {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    Measurable (poissonUnitCenteredMarkCount a B) :=
  Nat.measurable_floor.comp (measurable_poissonCenteredMarkCount measurableSet_Ioo hB).ennreal_toReal

theorem map_law_poissonUnitCenteredMarkCount (a : ℝ) {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    law.map (poissonUnitCenteredMarkCount a B) = law.map (poissonUnitCenteredMarkCount 0 B) := by
  let F (ν : ℝ≥0∞) := ⌊ν.toReal⌋₊
  have hF : Measurable F := Nat.measurable_floor.comp ENNReal.measurable_toReal
  change law.map (F ∘ poissonCenteredMarkCount (Ioo a (a+1)) B) =
    law.map (F ∘ poissonCenteredMarkCount (Ioo 0 (0+1)) B)
  rw [← Measure.map_map hF (measurable_poissonCenteredMarkCount measurableSet_Ioo hB),
    map_law_poissonCenteredMarkCount_Ioo_translate a 1 hB,zero_add,
    Measure.map_map hF (measurable_poissonCenteredMarkCount measurableSet_Ioo hB)]

theorem ae_poissonUnitCenteredMarkCount_eq (a : ℝ) {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    ∀ᵐ p ∂law, (poissonUnitCenteredMarkCount a B p : ℝ≥0∞) =
      poissonCenteredMarkCount (Ioo a (a+1)) B p := by
  filter_upwards [ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hp
  obtain ⟨k,hk⟩ := poissonCenteredMarkCount_Ioo_eq_nat (by simpa only [dist_zero_right] using hp)
    a (a+1) hB
  simp [poissonUnitCenteredMarkCount,hk]

theorem lintegral_poissonUnitCenteredMarkCount (a : ℝ) {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    (∫⁻ p, (poissonUnitCenteredMarkCount a B p : ℝ≥0∞) ∂law) = poissonCenteredSwitchMarkIntensity B := by
  rw [lintegral_congr_ae (ae_poissonUnitCenteredMarkCount_eq a hB)]
  change (∫⁻ p, poissonCenteredLineSwitchMeasure p (Ioo a (a+1) ×ˢ B) ∂law) = _
  rw [← expectedPoissonCenteredLineSwitchMeasure_apply (measurableSet_Ioo.prod hB),
    expectedPoissonCenteredLineSwitchMeasure_prod,Measure.prod_prod,Real.volume_Ioo]
  rw [show a+1-a=1 by ring,ENNReal.ofReal_one,one_mul]

end NHBandPoisson.PlanarPoissonSample
