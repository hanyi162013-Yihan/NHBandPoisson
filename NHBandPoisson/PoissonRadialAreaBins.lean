module

public import NHBandPoisson.PoissonOrderedArrivalLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! Equal-width bins on the radial-area axis have independent
Poisson counts of common rate equal to the bin width. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def radialAreaBin (h : ℝ) (m : ℕ) : Set ℂ :=
  radialArea ⁻¹' Ico ((m : ℝ) * h) (((m : ℝ) + 1) * h)

theorem measurableSet_radialAreaBin (h : ℝ) (m : ℕ) : MeasurableSet (radialAreaBin h m) :=
  continuous_radialArea.measurable measurableSet_Ico

theorem isBounded_radialAreaBin (h : ℝ) (m : ℕ) : Bornology.IsBounded (radialAreaBin h m) :=
  isBounded_radialArea_preimage (Metric.isBounded_Ico _ _)

theorem pairwiseDisjoint_radialAreaBin {h : ℝ} (hh : 0 < h) :
    Pairwise (Disjoint on radialAreaBin h) := by
  have hLeft {i j : ℕ} (hij : i < j) : Disjoint (radialAreaBin h i) (radialAreaBin h j) := by
    apply Set.disjoint_left.mpr
    intro w hi hj
    have hIJ : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_lt_of_ge ((mem_Ico.mp hj).1.trans' hIJ)) (mem_Ico.mp hi).2
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact hLeft h
  · exact (hLeft h).symm

theorem volume_radialAreaBin {h : ℝ} (hh : 0 < h) (m : ℕ) :
    (volume : Measure ℂ) (radialAreaBin h m) = ENNReal.ofReal h := by
  have hSub : Ico ((m : ℝ) * h) (((m : ℝ) + 1) * h) ⊆ Ici (0 : ℝ) := fun _ hz ↦
    (mul_nonneg (Nat.cast_nonneg m) hh.le).trans (mem_Ico.mp hz).1
  rw [radialAreaBin, ← radialAreaLebesgue_apply measurableSet_Ico, radialAreaLebesgue,
    Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hSub, Real.volume_Ico]
  congr 1
  ring

def radialAreaBinCounts (h : ℝ) (x : State) (m : ℕ) : ℕ :=
  borelWindowCount (radialAreaBin h m) x

theorem measurable_radialAreaBinCounts (h : ℝ) : Measurable (radialAreaBinCounts h) :=
  Measurable.of_eval fun m ↦ measurable_borelWindowCount (measurableSet_radialAreaBin h m)

set_option maxHeartbeats 1200000 in
theorem map_law_radialAreaBinCounts {h : ℝ} (hh : 0 < h) :
    law.map (radialAreaBinCounts h) = Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure h.toNNReal) := by
  classical
  apply Measure.eq_infinitePi
  intro J T hT
  let B (j : J) := radialAreaBin h j.val
  let F (x : State) (j : J) := radialAreaBinCounts h x j.val
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_borelWindowCount (measurableSet_radialAreaBin h j.val)
  have hDis (i j : J) (hij : i ≠ j) : volume (B i ∩ B j) = 0 := by
    have he : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    exact (measure_congr (by rw [(pairwiseDisjoint_radialAreaBin hh he).inter_eq])).trans measure_empty
  have hM (j : J) : MeasurableSet (B j) := measurableSet_radialAreaBin h j.val
  have hBb (j : J) : Bornology.IsBounded (B j) := isBounded_radialAreaBin h j.val
  have hLaw : law.map F = Measure.pi (fun _ : J ↦ poissonMeasure h.toNNReal) := by
    change borelWindowCountVectorLaw B = _
    calc
      _ = planarPoissonWindowCountVectorLaw B := borelWindowCountVectorLaw_eq_product hM hBb hDis
      _ = _ := by
        unfold planarPoissonWindowCountVectorLaw
        have he (j : J) : ((volume : Measure ℂ) (B j)).toNNReal = h.toNNReal := by
          rw [show volume (B j) = ENNReal.ofReal h from volume_radialAreaBin hh j.val]
          simp [ENNReal.ofReal]
        exact congrArg Measure.pi (funext fun j ↦ congrArg poissonMeasure (he j))
  have hSet : ((J : Set ℕ).pi T) = cylinder (α := fun _ : ℕ ↦ ℕ) J (univ.pi fun j : J ↦ T j.val) := by
    ext u
    simp [cylinder]
  have hBase : MeasurableSet (univ.pi (fun j : J ↦ T j.val)) :=
    MeasurableSet.univ_pi (fun j : J ↦ hT j.val)
  have hCyl : MeasurableSet (cylinder (α := fun _ : ℕ ↦ ℕ) J (univ.pi fun j : J ↦ T j.val)) := by
    let R (u : ℕ → ℕ) (j : J) := u j.val
    have hR : Measurable R := Measurable.of_eval fun j ↦ measurable_pi_apply j.val
    change MeasurableSet (R ⁻¹' (univ.pi fun j : J ↦ T j.val))
    exact hR hBase
  rw [hSet, Measure.map_apply (measurable_radialAreaBinCounts h) hCyl, cylinder, preimage_preimage]
  change law (F ⁻¹' (univ.pi fun j : J ↦ T j.val)) = _
  rw [← Measure.map_apply hF hBase, hLaw, Measure.pi_pi]
  exact J.prod_coe_sort (fun i : ℕ ↦ (poissonMeasure h.toNNReal) (T i))

def poissonBinOccupancyLaw (h : ℝ) : Measure Bool :=
  (poissonMeasure h.toNNReal).map (fun n : ℕ ↦ decide (0 < n))

instance (h : ℝ) : IsProbabilityMeasure (poissonBinOccupancyLaw h) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem poissonBinOccupancyLaw_false {h : ℝ} (hh : 0 < h) :
    poissonBinOccupancyLaw h {false} = ENNReal.ofReal (Real.exp (-h)) := by
  rw [poissonBinOccupancyLaw, Measure.map_apply Measurable.of_discrete (measurableSet_singleton false)]
  have he : (fun n : ℕ ↦ decide (0 < n)) ⁻¹' {false} = {0} := by ext n; simp
  rw [he, poissonMeasure_singleton, Real.coe_toNNReal _ hh.le]
  simp

theorem poissonBinOccupancyLaw_true {h : ℝ} (hh : 0 < h) :
    poissonBinOccupancyLaw h {true} = 1 - ENNReal.ofReal (Real.exp (-h)) := by
  have he : ({false} : Set Bool)ᶜ = {true} := by ext b; cases b <;> simp
  rw [← he, prob_compl_eq_one_sub (measurableSet_singleton false), poissonBinOccupancyLaw_false hh]

def radialAreaBinOccupied (h : ℝ) (x : State) (m : ℕ) : Bool :=
  decide (0 < radialAreaBinCounts h x m)

theorem map_law_radialAreaBinOccupied {h : ℝ} (hh : 0 < h) :
    law.map (radialAreaBinOccupied h) = Measure.infinitePi (fun _ : ℕ ↦ poissonBinOccupancyLaw h) := by
  let F (u : ℕ → ℕ) (m : ℕ) := decide (0 < u m)
  have hF : Measurable F := Measurable.of_eval fun m ↦ Measurable.of_discrete.comp (measurable_pi_apply m)
  change law.map (F ∘ radialAreaBinCounts h) = _
  rw [← Measure.map_map hF (measurable_radialAreaBinCounts h), map_law_radialAreaBinCounts hh]
  exact Measure.infinitePi_map_pi _ (fun _ ↦ Measurable.of_discrete)

end NHBandPoisson.PlanarPoissonSample
