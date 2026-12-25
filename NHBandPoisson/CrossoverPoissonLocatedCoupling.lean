module

public import NHBandPoisson.CrossoverBernoulliPoissonCoupling
public import NHBandPoisson.PoissonIIDCountVector

/-! Couple Bernoulli and Poisson counts using the same sample locations,
and project to the counts in any finite family of disjoint windows. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

def crossoverCountVectorCost {I : Type*} [Fintype I] (a b : I → ℕ) : ℝ :=
  ∑ i, |(a i:ℝ)-(b i:ℝ)|

theorem crossoverCountVectorCost_triangle {I : Type*} [Fintype I] (a b c : I → ℕ) :
    crossoverCountVectorCost a c ≤ crossoverCountVectorCost a b + crossoverCountVectorCost b c := by
  unfold crossoverCountVectorCost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (a i:ℝ) (b i:ℝ) (c i:ℝ)

private theorem crossoverCountVectorCost_comm {I : Type*} [Fintype I] (a b : I → ℕ) :
    crossoverCountVectorCost a b = crossoverCountVectorCost b a := by
  unfold crossoverCountVectorCost
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

theorem crossoverCountVectorCost_poissonIIDNatWindowCounts {X I : Type*} [Fintype I]
    (D : I → Set X) (hD : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (w : ℕ → X) (n m : ℕ) :
    crossoverCountVectorCost (fun i ↦ poissonIIDNatWindowCount (D i) (n,w))
      (fun i ↦ poissonIIDNatWindowCount (D i) (m,w)) ≤ |(n:ℝ)-(m:ℝ)| := by
  classical
  let C (n : ℕ) (i : I) := poissonIIDNatWindowCount (D i) (n,w)
  have hSucc (m : ℕ) (i : I) :
      C (m+1) i = C m i + if w m∈D i then 1 else 0 := by
    change ((Finset.range (m+1)).filter (fun j ↦ w j∈D i)).card =
      ((Finset.range m).filter (fun j ↦ w j∈D i)).card + _
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : w m∈D i
    · rw [ite_eq_left h,ite_eq_left h,Finset.card_insert_of_notMem]
      exact fun hx ↦ Finset.notMem_range_self (Finset.mem_filter.mp hx).1
    · simp [h]
  have hStep (m : ℕ) : crossoverCountVectorCost (C m) (C (m+1)) ≤ 1 := by
    unfold crossoverCountVectorCost
    have he (i : I) : |(C m i:ℝ)-(C (m+1) i:ℝ)| = if w m∈D i then 1 else 0 := by
      rw [hSucc,Nat.cast_add,sub_add_cancel_left,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
      split_ifs <;> norm_num
    simp_rw [he]
    by_cases hx : ∃ i, w m∈D i
    · obtain ⟨i,hi⟩ := hx
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        have hNo : w m∉D j := fun hjx ↦ Set.disjoint_left.mp (hD hj) hjx hi
        simp [hNo]
      · simp
    · push Not at hx
      simp [hx]
  have hMono (a b : ℕ) (h : a ≤ b) :
      crossoverCountVectorCost (C a) (C b) ≤ (b:ℝ)-(a:ℝ) := by
    induction b, h using Nat.le_induction with
    | base => simp [crossoverCountVectorCost]
    | succ b hab ih =>
      have hh := crossoverCountVectorCost_triangle (C a) (C b) (C (b+1))
      have h' := hh.trans (add_le_add ih (hStep b))
      exact h'.trans_eq (by push_cast; ring)
  change crossoverCountVectorCost (C n) (C m) ≤ _
  rcases le_total n m with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact hMono n m h
  · rw [crossoverCountVectorCost_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact hMono m n h

/-- The law of one Bernoulli trial with its location drawn from the same law
as the Poisson positions, observed through the rectangle counts. -/
def crossoverLocatedBernoulliCountLaw {X I : Type*} [MeasurableSpace X] [Fintype I]
    (p : unitInterval) (ν : Measure X) (D : I → Set X) : Measure (I → ℕ) :=
  ((bernoulliMeasure (1:ℕ) 0 p).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
    (fun s i ↦ poissonIIDNatWindowCount (D i) s)

/-- Read both count vectors from a single sequence of sampled locations. -/
def crossoverLocatedCountPair {X I : Type*} [Fintype I]
    (D : I → Set X) (s : (ℕ × ℕ) × (ℕ → X)) : (I → ℕ) × (I → ℕ) :=
  (fun i ↦ poissonIIDNatWindowCount (D i) (s.1.1,s.2),
   fun i ↦ poissonIIDNatWindowCount (D i) (s.1.2,s.2))

theorem measurable_crossoverLocatedCountPair {X I : Type*} [MeasurableSpace X] [Fintype I]
    {D : I → Set X} (hD : ∀ i,MeasurableSet (D i)) : Measurable (crossoverLocatedCountPair D) := by
  have hV : Measurable (fun (s : PoissonIIDSample X) i ↦ poissonIIDNatWindowCount (D i) s) :=
    Measurable.of_eval fun i ↦ measurable_poissonIIDNatWindowCount (hD i)
  exact (hV.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (hV.comp (measurable_fst.snd.prodMk measurable_snd))

def crossoverLocatedBernoulliPoissonCountCoupling {X I : Type*} [MeasurableSpace X] [Fintype I]
    (p : unitInterval) (ν : Measure X) (D : I → Set X) : Measure ((I → ℕ) × (I → ℕ)) :=
  ((crossoverBernoulliPoissonCountCoupling p).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
    (crossoverLocatedCountPair D)

theorem crossoverLocatedBernoulliPoissonCountCoupling_spec
    {X I : Type*} [MeasurableSpace X] [Fintype I] (p : unitInterval)
    (ν : Measure X) [IsProbabilityMeasure ν] {D : I → Set X}
    (hD : ∀ i, MeasurableSet (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    let Γ := crossoverLocatedBernoulliPoissonCountCoupling p ν D
    Γ.map Prod.fst = crossoverLocatedBernoulliCountLaw p ν D ∧
    Γ.map Prod.snd = poissonIIDCountVectorLaw (unitInterval.toNNReal p) ν D ∧
    Integrable (fun x ↦ crossoverCountVectorCost x.1 x.2) Γ ∧
    (∫ x, crossoverCountVectorCost x.1 x.2 ∂Γ) ≤ (p:ℝ)^2 := by
  let γ := crossoverBernoulliPoissonCountCoupling p
  obtain ⟨hF,hS,hI,hC⟩ := crossoverBernoulliPoissonCountCoupling_spec p
  let ξ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let V (s : PoissonIIDSample X) (i : I) := poissonIIDNatWindowCount (D i) s
  let A (s : (ℕ×ℕ)×(ℕ→X)) := ((s.1.1,s.2),(s.1.2,s.2))
  let Γ := (γ.prod ξ).map (Prod.map V V ∘ A)
  have hV : Measurable V := Measurable.of_eval fun i ↦ measurable_poissonIIDNatWindowCount (hD i)
  have hA : Measurable A := (measurable_fst.fst.prodMk measurable_snd).prodMk
    (measurable_fst.snd.prodMk measurable_snd)
  have hΓ : Measurable (Prod.map V V ∘ A) := (hV.prodMap hV).comp hA
  have hfst : Measurable (Prod.fst : ℕ×ℕ → ℕ) := measurable_fst
  have hsnd : Measurable (Prod.snd : ℕ×ℕ → ℕ) := measurable_snd
  change Γ.map Prod.fst=_ ∧ Γ.map Prod.snd=_ ∧ _
  refine ⟨?_,?_,?_⟩
  · change ((γ.prod ξ).map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst hΓ]
    change (γ.prod ξ).map (V ∘ Prod.map Prod.fst id) = _
    rw [← Measure.map_map hV (hfst.prodMap measurable_id),← Measure.map_prod_map _ _ hfst measurable_id,
      Measure.map_id,hF]
    rfl
  · change ((γ.prod ξ).map _).map Prod.snd = _
    rw [Measure.map_map measurable_snd hΓ]
    change (γ.prod ξ).map (V ∘ Prod.map Prod.snd id) = _
    rw [← Measure.map_map hV (hsnd.prodMap measurable_id),← Measure.map_prod_map _ _ hsnd measurable_id,
      Measure.map_id,hS]
    rfl
  let d (x : (I→ℕ)×(I→ℕ)) := crossoverCountVectorCost x.1 x.2
  have hd : Measurable d := Measurable.of_discrete
  let e (x : (ℕ×ℕ)×(ℕ→X)) := |(x.1.1:ℝ)-(x.1.2:ℝ)|
  have he : Measurable (fun x : ℕ×ℕ ↦ |(x.1:ℝ)-(x.2:ℝ)|) := Measurable.of_discrete
  have hMP : MeasurePreserving Prod.fst (γ.prod ξ) γ := measurePreserving_fst
  have heI : Integrable e (γ.prod ξ) :=
    (integrable_map_measure he.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hMP.map_eq.symm ▸ hI)
  have hBound (x : (ℕ×ℕ)×(ℕ→X)) :
      d ((Prod.map V V ∘ A) x) ≤ e x :=
    crossoverCountVectorCost_poissonIIDNatWindowCounts D hDis x.2 x.1.1 x.1.2
  have hNonneg (x : (I→ℕ)×(I→ℕ)) : 0 ≤ d x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdI : Integrable (d ∘ (Prod.map V V ∘ A)) (γ.prod ξ) :=
    heI.mono' (hd.comp hΓ).aestronglyMeasurable (ae_of_all _ fun x ↦
      (Real.norm_of_nonneg (hNonneg _)).trans_le (hBound x))
  refine ⟨(integrable_map_measure hd.aestronglyMeasurable hΓ.aemeasurable).mpr hdI,?_⟩
  change (∫ x,d x ∂Γ) ≤ _
  rw [integral_map hΓ.aemeasurable hd.aestronglyMeasurable]
  refine (integral_mono hdI heI hBound).trans ?_
  have heInt : (∫ x,e x ∂γ.prod ξ) = ∫ z : ℕ×ℕ, |(z.1:ℝ)-(z.2:ℝ)| ∂γ := by
    calc
      _ = ∫ z : ℕ×ℕ, |(z.1:ℝ)-(z.2:ℝ)| ∂(γ.prod ξ).map Prod.fst :=
        (integral_map measurable_fst.aemeasurable he.aestronglyMeasurable).symm
      _ = _ := by rw [hMP.map_eq]
  exact heInt.trans_le hC

theorem exists_crossoverLocatedBernoulliPoisson_countCoupling
    {X I : Type*} [MeasurableSpace X] [Fintype I] (p : unitInterval)
    (ν : Measure X) [IsProbabilityMeasure ν] {D : I → Set X}
    (hD : ∀ i, MeasurableSet (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    ∃ Γ : Measure ((I → ℕ) × (I → ℕ)),
      Γ.map Prod.fst = crossoverLocatedBernoulliCountLaw p ν D ∧
      Γ.map Prod.snd = poissonIIDCountVectorLaw (unitInterval.toNNReal p) ν D ∧
      Integrable (fun x ↦ crossoverCountVectorCost x.1 x.2) Γ ∧
      (∫ x, crossoverCountVectorCost x.1 x.2 ∂Γ) ≤ (p:ℝ)^2 :=
  ⟨crossoverLocatedBernoulliPoissonCountCoupling p ν D,
    crossoverLocatedBernoulliPoissonCountCoupling_spec p ν hD hDis⟩

end NHBandPoisson
