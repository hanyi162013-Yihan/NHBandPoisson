module

public import NHBandPoisson.BernoulliProductPrefix

/-! Removing the initial segment through the first success leaves an
independent copy of the original binary sequence. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical ENNReal

namespace NHBandPoisson

def binaryHasSuccess : Set (ℕ → Bool) := {u | ∃ n, u n = true}

theorem measurableSet_binaryHasSuccess : MeasurableSet binaryHasSuccess := by
  have he : binaryHasSuccess = ⋃ n, {u : ℕ → Bool | u n = true} := by ext u; simp [binaryHasSuccess]
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  have hM : Measurable (fun u : ℕ → Bool ↦ u n) := measurable_pi_apply n
  exact hM (measurableSet_singleton true)

def binaryFirstSuccess (u : ℕ → Bool) : ℕ :=
  if h : u ∈ binaryHasSuccess then Nat.find h else 0

theorem measurable_binaryFirstSuccess : Measurable binaryFirstSuccess := by
  let F (u : binaryHasSuccess) := Nat.find u.property
  have hF : Measurable F := by
    apply Measurable.find (p := fun n (u : binaryHasSuccess) ↦ u.val n = true)
      (f := fun n _ ↦ n) (fun _ ↦ measurable_const)
    intro n
    have hM : Measurable (fun u : binaryHasSuccess ↦ u.val n) := (measurable_pi_apply n).comp measurable_subtype_coe
    exact hM (measurableSet_singleton true)
  exact hF.dite (g := fun _ ↦ 0) measurable_const measurableSet_binaryHasSuccess

def binarySuccessPrefix (n : ℕ) (i : Fin (n + 1)) : Bool :=
  decide (i.val = n)

theorem binaryFirstSuccess_eq_iff_prefix {u : ℕ → Bool} (hu : u ∈ binaryHasSuccess) (n : ℕ) :
    binaryFirstSuccess u = n ↔ (fun i : Fin (n + 1) ↦ u i.val) = binarySuccessPrefix n := by
  unfold binaryFirstSuccess
  rw [dite_eq_left hu]
  have hs : u (Nat.find hu) = true := Nat.find_spec hu
  refine ⟨fun h ↦ funext (fun i ↦ ?_), fun h ↦ ?_⟩
  · by_cases hi : i.val = n
    · simp only [binarySuccessPrefix, hi, decide_true]
      rwa [← h]
    · have hLt : i.val < Nat.find hu := by
        rw [h]
        exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi
      simp only [binarySuccessPrefix, hi, decide_false]
      exact Bool.eq_false_iff.mpr (Nat.find_min hu hLt)
  · have hTrue : u n = true := by
      simpa [binarySuccessPrefix] using congrFun h (Fin.last n)
    apply le_antisymm (Nat.find_min' hu hTrue)
    by_contra! hn
    let i : Fin (n + 1) := ⟨Nat.find hu, hn.trans (Nat.lt_succ_self n)⟩
    have he := congrFun h i
    have hFalse : u (Nat.find hu) = false := by simp [i, binarySuccessPrefix, hn.ne] at he; exact he
    exact Bool.false_ne_true (hFalse.symm.trans hs)

def binaryAfterFirstSuccess (u : ℕ → Bool) (j : ℕ) : Bool :=
  u (binaryFirstSuccess u + 1 + j)

theorem measurable_binaryAfterFirstSuccess : Measurable binaryAfterFirstSuccess := by
  apply Measurable.of_eval
  intro j
  let f (p : ℕ × (ℕ → Bool)) := p.2 (p.1 + 1 + j)
  have hF : Measurable f := measurable_from_prod_countable_right (fun n ↦ measurable_pi_apply (n + 1 + j))
  exact hF.comp (measurable_binaryFirstSuccess.prodMk measurable_id)

theorem map_binaryFirstSuccess_afterFirstSuccess_apply {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν {false} < 1) (n : ℕ) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
    (P.map (fun u ↦ (binaryFirstSuccess u, binaryAfterFirstSuccess u))) ({n} ×ˢ B) =
      (ν {false}) ^ n * ν {true} * P B := by
  intro P
  let G (u : ℕ → Bool) := (binaryFirstSuccess u, binaryAfterFirstSuccess u)
  let F (u : ℕ → Bool) (j : Fin (n + 1)) := u j.val
  let T (u : ℕ → Bool) (j : ℕ) := u (n + 1 + j)
  have hG : Measurable G := measurable_binaryFirstSuccess.prodMk measurable_binaryAfterFirstSuccess
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have hT : Measurable T := Measurable.of_eval fun j ↦ measurable_pi_apply (n + 1 + j)
  have hA : P (G ⁻¹' ({n} ×ˢ B)) = P ((fun u ↦ (F u, T u)) ⁻¹' ({binarySuccessPrefix n} ×ˢ B)) := by
    apply measure_congr
    filter_upwards [ae_exists_binarySuccess ν hν] with u hu
    apply propext
    change (binaryFirstSuccess u = n ∧ binaryAfterFirstSuccess u ∈ B) ↔
      F u = binarySuccessPrefix n ∧ T u ∈ B
    have hEq := binaryFirstSuccess_eq_iff_prefix hu n
    have hShift (h : binaryFirstSuccess u = n) : binaryAfterFirstSuccess u = T u := by
      funext j
      change u (binaryFirstSuccess u + 1 + j) = u (n + 1 + j)
      rw [h]
    exact ⟨fun ⟨h, hb⟩ ↦ ⟨hEq.mp h, hShift h ▸ hb⟩,
      fun ⟨h, hb⟩ ↦ ⟨hEq.mpr h, (hShift (hEq.mpr h)).symm ▸ hb⟩⟩
  rw [Measure.map_apply hG ((measurableSet_singleton n).prod hB), hA,
    ← Measure.map_apply (hF.prodMk hT) ((measurableSet_singleton _).prod hB)]
  have hProd := (indepFun_productPrefix_shift ν (n + 1)).map_prod_eq_prod_map_map
    hF.aemeasurable hT.aemeasurable
  rw [hProd, map_infinitePi_prefix, map_infinitePi_shift, Measure.prod_prod, Measure.pi_singleton]
  congr 1
  rw [Fin.prod_univ_castSucc]
  have hFalse (i : Fin n) : binarySuccessPrefix n i.castSucc = false := by
    simp [binarySuccessPrefix, Nat.ne_of_lt i.isLt]
  have hTrue : binarySuccessPrefix n (Fin.last n) = true := by simp [binarySuccessPrefix]
  simp only [hFalse, hTrue, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem map_infinitePi_binaryFirstSuccess_singleton {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν {false} < 1) (n : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ ν)).map binaryFirstSuccess) {n} = (ν {false}) ^ n * ν {true} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have h := map_binaryFirstSuccess_afterFirstSuccess_apply hν n MeasurableSet.univ
  change (P.map (fun u ↦ (binaryFirstSuccess u, binaryAfterFirstSuccess u))) ({n} ×ˢ univ) =
    ν {false} ^ n * ν {true} * P univ at h
  rw [Measure.map_apply (measurable_binaryFirstSuccess.prodMk measurable_binaryAfterFirstSuccess)
    ((measurableSet_singleton n).prod MeasurableSet.univ), measure_univ, mul_one] at h
  rw [Measure.map_apply measurable_binaryFirstSuccess (measurableSet_singleton n)]
  have he : (fun u ↦ (binaryFirstSuccess u, binaryAfterFirstSuccess u)) ⁻¹'
      ({n} ×ˢ (univ : Set (ℕ → Bool))) = binaryFirstSuccess ⁻¹' {n} := by ext u; simp
  rwa [he] at h

theorem map_infinitePi_binaryFirstSuccess_afterFirstSuccess {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν {false} < 1) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
    P.map (fun u ↦ (binaryFirstSuccess u, binaryAfterFirstSuccess u)) = (P.map binaryFirstSuccess).prod P := by
  intro P
  apply Measure.ext_prod
  intro A B _hA hB
  have hSet : A ×ˢ B = ⋃ a : A, ({a.val} : Set ℕ) ×ˢ B := by ext p; simp
  have hDis : Pairwise (fun a b : A ↦ Disjoint (({a.val} : Set ℕ) ×ˢ B) ({b.val} ×ˢ B)) := by
    intro a b hab
    exact (Set.disjoint_singleton.mpr (fun he ↦ hab (Subtype.ext he))).set_prod_left B B
  have hM (a : A) : MeasurableSet (({a.val} : Set ℕ) ×ˢ B) := (measurableSet_singleton _).prod hB
  rw [hSet, measure_iUnion hDis hM, measure_iUnion hDis hM]
  apply tsum_congr
  intro a
  rw [map_binaryFirstSuccess_afterFirstSuccess_apply hν _ hB, Measure.prod_prod,
    map_infinitePi_binaryFirstSuccess_singleton hν]

end NHBandPoisson
