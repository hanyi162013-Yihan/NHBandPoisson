module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A finite prefix and its remaining tail are independent under
a countable product measure. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology

namespace NHBandPoisson

theorem indepFun_productPrefix_shift {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) :
    IndepFun (fun u (i : Fin n) ↦ u i.val) (fun u (i : ℕ) ↦ u (n + i))
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  let S : Set ℕ := Iio n
  let T : Set ℕ := Ici n
  have hDis : Disjoint S T := Set.disjoint_left.mpr fun i hi hj ↦
    (not_lt_of_ge (show n ≤ i from hj)) (show i < n from hi)
  have hInd : iIndepFun (fun i (u : ℕ → X) ↦ u i) (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  let F (a : S → X) (i : Fin n) := a ⟨i.val, i.isLt⟩
  let G (a : T → X) (i : ℕ) := a ⟨n + i, Nat.le_add_right _ _⟩
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hG : Measurable G := Measurable.of_eval fun i ↦ measurable_pi_apply _
  exact (hInd.indepFun_set S T hDis (fun i ↦ measurable_pi_apply i)).comp hF hG

theorem map_infinitePi_prefix {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun u (i : Fin n) ↦ u i.val) =
      Measure.pi (fun _ : Fin n ↦ ν) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

theorem map_infinitePi_shift {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun u (i : ℕ) ↦ u (n + i)) =
      Measure.infinitePi (fun _ : ℕ ↦ ν) :=
  Measure.map_infinitePi_infinitePi_of_inj (fun _i _j hij ↦ Nat.add_left_cancel hij)

theorem ae_exists_binarySuccess (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : ν {false} < 1) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∃ n, u n = true := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let E := {u : ℕ → Bool | ∀ n, u n = false}
  have hBound (n : ℕ) : P E ≤ ν {false} ^ n := by
    let F (u : ℕ → Bool) (i : Fin n) := u i.val
    let T := univ.pi (fun _ : Fin n ↦ ({false} : Set Bool))
    have hT : MeasurableSet T := MeasurableSet.univ_pi (fun _ ↦ measurableSet_singleton false)
    have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
    have hSub : E ⊆ F ⁻¹' T := fun u hu ↦ mem_univ_pi.mpr (fun i ↦ hu i.val)
    apply (measure_mono hSub).trans
    rw [← Measure.map_apply hF hT, show P.map F = _ from map_infinitePi_prefix ν n,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hZero : P E = 0 := by
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hν)
      (Eventually.of_forall hBound)) bot_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZero] with u hu
  by_contra! h
  apply hu
  exact fun n ↦ Bool.eq_false_iff.mpr (h n)

end NHBandPoisson
