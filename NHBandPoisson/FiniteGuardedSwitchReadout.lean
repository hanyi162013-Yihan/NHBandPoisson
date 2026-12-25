module

public import NHBandPoisson.GuardedSwitchDisks
public import NHBandPoisson.PoissonLineSwitchLocality

/-! A finite enumerated Poisson restriction gives the same guarded
insertion identity as the geometric nearest-tie family. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.FinitePlanarPoisson

def finiteSwitchCountReal (r : ℝ) (q : State) : ℝ :=
  (finiteLocalLineSwitchMeasure 0 r q univ).toReal

theorem measurable_finiteSwitchCountReal (r : ℝ) : Measurable (finiteSwitchCountReal r) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_finiteLocalLineSwitchMeasure 0 r)).ennreal_toReal

theorem finiteSwitchCountReal_eq_ncard (r : ℝ) (q : State)
    (h : Injective (fun i : Fin q.1 ↦ dist (q.2 i.val) (0:ℂ))) :
    finiteSwitchCountReal r q = ((nearestTieTimes (fun i : Fin q.1 ↦ q.2 i.val) ∩ Ioo 0 r).ncard:ℝ) := by
  let x (i : Fin q.1) := q.2 i.val
  let T := nearestTieTimes x ∩ Ioo 0 r
  have hFin : T.Finite := (nearestTieTimes_finite_of_injective x h).inter_of_left _
  change ((lineSwitchCountingMeasure x).restrict (Ioo 0 (0+r)) univ).toReal = _
  rw [zero_add,Measure.restrict_apply_univ,lineSwitchCountingMeasure,image_lineProperTiePairs_eq x h,
    Measure.restrict_apply measurableSet_Ioo,inter_comm (Ioo 0 r)]
  change (Measure.count T).toReal = _
  rw [Measure.count_apply hFin.measurableSet,← hFin.cast_ncard_eq]
  simp [T,x]

theorem finiteSwitchCountReal_append_zero (r : ℝ) (b : ℕ → ℂ) (q : State) :
    finiteSwitchCountReal r (appendState (0,b) q) = finiteSwitchCountReal r q := by
  congr 1
  apply Prod.ext
  · exact Nat.zero_add q.1
  · funext i
    simp [appendState]

theorem finiteSwitchCountReal_append_one (r c : ℝ) (b : ℕ → ℂ) (q : State)
    (hp : 0 < c-2) (hq : c+2 < r)
    (h₀ : Injective (fun i : Fin q.1 ↦ dist (q.2 i.val) (0:ℂ)))
    (h₁ : Injective (fun i : Fin (appendState (1,b) q).1 ↦ dist ((appendState (1,b) q).2 i.val) (0:ℂ)))
    (hMid : b 0 ∈ ball (c : ℂ) (1/8))
    {l j : Fin q.1} (hLeft : q.2 l.val ∈ ball ((c-1:ℝ):ℂ) (1/8))
    (hRight : q.2 j.val ∈ ball ((c+1:ℝ):ℂ) (1/8))
    (hFar : ∀ k : Fin q.1, k ≠ l → k ≠ j → q.2 k.val ∉ ball (c:ℂ) 8) :
    finiteSwitchCountReal r (appendState (1,b) q) = finiteSwitchCountReal r q + 1 := by
  let x (i : Fin q.1) := q.2 i.val
  let y (i : Fin (appendState (1,b) q).1) := (appendState (1,b) q).2 i.val
  let e : Option (Fin q.1) ≃ Fin (appendState (1,b) q).1 :=
    (finSuccEquiv q.1).symm.trans (finCongr (Nat.add_comm q.1 1))
  have he : y ∘ e = fun i ↦ i.elim (b 0) x := by
    funext i
    cases i with
    | none =>
      have hVal : (e none).val = 0 := by
        rw [show e none = finCongr (Nat.add_comm q.1 1) ((finSuccEquiv q.1).symm none) from rfl,finSuccEquiv_symm_none]
        rfl
      change (if (e none).val < 1 then b (e none).val else q.2 ((e none).val-1)) = b 0
      rw [hVal,ite_eq_left Nat.zero_lt_one]
    | some i =>
      have hVal : (e (some i)).val = i.val + 1 := by
        rw [show e (some i) = finCongr (Nat.add_comm q.1 1) ((finSuccEquiv q.1).symm (some i)) from rfl,finSuccEquiv_symm_some]
        rfl
      change (if (e (some i)).val < 1 then b (e (some i)).val else q.2 ((e (some i)).val-1)) = q.2 i.val
      rw [hVal,ite_eq_right (by omega),Nat.add_sub_cancel]
  have hEq : nearestTieTimes y = nearestTieTimes (fun i : Option (Fin q.1) ↦ i.elim (b 0) x) := by
    rw [← he,nearestTieTimes_comp_equiv]
  rw [finiteSwitchCountReal_eq_ncard r _ h₁,finiteSwitchCountReal_eq_ncard r _ h₀]
  change ((nearestTieTimes y ∩ Ioo 0 r).ncard:ℝ) = ((nearestTieTimes x ∩ Ioo 0 r).ncard:ℝ)+1
  rw [hEq,ncard_nearestTieTimes_insert_eq_add_one_of_disks x hp hq hLeft hMid hRight hFar
    ((nearestTieTimes_finite_of_injective x h₀).inter_of_left _),Nat.cast_add,Nat.cast_one]

theorem measure_configuration_apply_eq_finitePointWindowCount (q : State) {B : Set ℂ}
    (hB : MeasurableSet B) :
    (configuration q).measure B = (finitePointWindowCount (fun i : Fin q.1 ↦ q.2 i.val) B:ℝ≥0∞) := by
  have he : (configuration q).measure = (PlanarVagueMeasure.ofFinite (fun i : Fin q.1 ↦ q.2 i.val)).measure := by
    rw [measure_configuration, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [he,measure_ofFinite_eq_windowCount _ hB]

theorem measure_configuration_univ_eq_count (q : State) :
    (configuration q).measure univ = (q.1 : ℝ≥0∞) := by
  classical
  rw [measure_configuration_apply_eq_finitePointWindowCount q MeasurableSet.univ]
  simp [finitePointWindowCount]

theorem exists_unique_activeLabel_of_measure_configuration_eq_one (q : State) {B : Set ℂ}
    (hB : MeasurableSet B) (h : (configuration q).measure B = 1) :
    ∃! i : Fin q.1, q.2 i.val ∈ B := by
  classical
  rw [measure_configuration_apply_eq_finitePointWindowCount q hB] at h
  have hCard : finitePointWindowCount (fun i : Fin q.1 ↦ q.2 i.val) B = 1 := by exact_mod_cast h
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hCard
  have hj (j : Fin q.1) : q.2 j.val ∈ B ↔ j = i := by
    have he : j ∈ Finset.univ.filter (fun k : Fin q.1 ↦ q.2 k.val ∈ B) ↔ j ∈ ({i} : Finset (Fin q.1)) :=
      hi ▸ Iff.rfl
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using he
  exact ⟨i,(hj i).mpr rfl,fun j hJ ↦ (hj j).mp hJ⟩

theorem activeLabel_notMem_of_measure_configuration_eq_zero (q : State) {B : Set ℂ}
    (hB : MeasurableSet B) (h : (configuration q).measure B = 0) (j : Fin q.1) :
    q.2 j.val ∉ B := by
  classical
  intro hJ
  have hL := dirac_le_configuration_of_activeLabel q j B
  rw [Measure.dirac_apply' _ hB, indicator_of_mem hJ,Pi.one_apply,h] at hL
  exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞) < 1)) hL

end NHBandPoisson.FinitePlanarPoisson
