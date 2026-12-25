module

public import NHBandPoisson.CrossoverCountMomentDetermination
public import NHBandPoisson.RingSpectralFactorialIntensity
public import NHBandPoisson.PoissonWindowCountVariation

/-! The mixed factorial moments of disjoint window counts are the
factorial intensities tested on the corresponding product windows. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

set_option maxHeartbeats 2200000 in
private theorem card_windowOrderedEmbeddings {K E : Type*} [Fintype K] [Fintype E]
    (p : I → ℕ) (e : (Σ i, Fin (p i)) ≃ K) (s : I → Finset E)
    (hDis : Pairwise (fun i j ↦ Disjoint (s i) (s j))) [DecidableEq E] :
    Nat.card {f : K ↪ E // ∀ j, f j ∈ s (e.symm j).1} =
      ∏ i, (s i).card.descFactorial (p i) := by
  classical
  let Y := {f : K ↪ E // ∀ j, f j ∈ s (e.symm j).1}
  let Z := ∀ i, Fin (p i) ↪ s i
  let F (f : Y) (i : I) : Fin (p i) ↪ s i :=
    ⟨fun j ↦ ⟨f.val (e ⟨i, j⟩), by simpa only [e.symm_apply_apply] using f.property (e ⟨i, j⟩)⟩,
      fun j j' h ↦ by
        have he := e.injective (f.val.injective (congrArg Subtype.val h))
        exact (Sigma.mk.inj_iff.mp he).2.eq⟩
  let A (g : Z) (j : K) : E := (g (e.symm j).1 (e.symm j).2).val
  have hA (g : Z) : Function.Injective (A g) := by
    intro j j' h
    rcases hi : e.symm j with ⟨i, a⟩
    rcases hi' : e.symm j' with ⟨i', a'⟩
    change (g (e.symm j).1 (e.symm j).2).val = (g (e.symm j').1 (e.symm j').2).val at h
    have hEq : (g i a).val = (g i' a').val := by rw [hi, hi'] at h; exact h
    have hiEq : i = i' := by
      by_contra hn
      exact Finset.disjoint_left.mp (hDis hn) (g i a).property (hEq ▸ (g i' a').property)
    subst i'
    have ha : a = a' := (g i).injective (Subtype.ext hEq)
    apply e.symm.injective
    rw [hi, hi', ha]
  let G (g : Z) : Y := ⟨⟨A g, hA g⟩, fun j ↦ (g (e.symm j).1 (e.symm j).2).property⟩
  have hEquiv : Y ≃ Z :=
    { toFun := F
      invFun := G
      left_inv := fun f ↦ Subtype.ext (Function.Embedding.ext fun j ↦ by
        change f.val (e (e.symm j)) = f.val j
        rw [e.apply_symm_apply])
      right_inv := fun g ↦ funext fun i ↦ Function.Embedding.ext fun j ↦ Subtype.ext (by
        change (g (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2).val = (g i j).val
        rw [e.symm_apply_apply]) }
  change Nat.card Y = _
  rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card]
  simp only [Z, Fintype.card_pi, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

def crossoverWindowFactorialSlotEquiv (p : I → ℕ) : (Σ i, Fin (p i)) ≃ Fin (∑ i, p i) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin])

def crossoverWindowFactorialTest (p : I → ℕ) (D : I → Set ℂ) : Set (Fin (∑ i, p i) → ℂ) :=
  {z | ∀ j, z j ∈ D ((crossoverWindowFactorialSlotEquiv p).symm j).1}

theorem measurableSet_crossoverWindowFactorialTest (p : I → ℕ) (D : I → Set ℂ)
    (hD : ∀ i, MeasurableSet (D i)) : MeasurableSet (crossoverWindowFactorialTest p D) := by
  change MeasurableSet {z : Fin (∑ i, p i) → ℂ | ∀ j,
    z j ∈ D ((crossoverWindowFactorialSlotEquiv p).symm j).1}
  rw [show {z : Fin (∑ i, p i) → ℂ | ∀ j, z j ∈ D ((crossoverWindowFactorialSlotEquiv p).symm j).1} =
      ⋂ j, (fun z ↦ z j) ⁻¹' D ((crossoverWindowFactorialSlotEquiv p).symm j).1 from by ext z; simp]
  exact MeasurableSet.iInter fun j ↦ (hD _).preimage (measurable_pi_apply j)

set_option maxHeartbeats 2700000 in
theorem lintegral_scaledBandWindowCountVectorLaw_mixedFactorial
    {W L : ℕ} (μ : Measure (BandMatrix W L)) (s : ℝ) (a : ℂ) (p : I → ℕ)
    (D : I → Set ℂ) (hD : ∀ i, MeasurableSet (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    (∫⁻ x, ENNReal.ofReal (crossoverMixedCountFactorial p x) ∂scaledBandWindowCountVectorLaw μ s a D) =
      bandSpectralFactorialIntensity μ (∑ i, p i) s a (crossoverWindowFactorialTest p D) := by
  classical
  let B := BandEigenvalueIndex W L
  let Z := Fin (∑ i, p i) → ℂ
  let T := crossoverWindowFactorialTest p D
  let F := T.indicator (1 : Z → ℝ≥0∞)
  have hT : MeasurableSet T := measurableSet_crossoverWindowFactorialTest p D hD
  have hF : Measurable F := measurable_const.indicator hT
  have hMeasure : (∫⁻ z, F z ∂bandSpectralFactorialIntensity μ (∑ i, p i) s a) =
      bandSpectralFactorialIntensity μ (∑ i, p i) s a T := by
    unfold F
    rw [lintegral_indicator hT]
    change (∫⁻ _ in T, (1 : ℝ≥0∞) ∂bandSpectralFactorialIntensity μ (∑ i, p i) s a) = _
    rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [← hMeasure, lintegral_bandSpectralFactorialIntensity _ _ _ hF]
  unfold scaledBandWindowCountVectorLaw
  rw [lintegral_map (show Measurable (fun x : I → ℕ ↦ ENNReal.ofReal (crossoverMixedCountFactorial p x))
      from Measurable.of_discrete) (measurable_scaledBandWindowCountVector s a hD)]
  apply lintegral_congr
  intro X
  let z (j : B) := (s : ℂ) * (orderedEigenvalues X j - a)
  let E (i : I) := (Finset.univ : Finset B).filter fun j ↦ z j ∈ D i
  have hE : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
    intro i j h
    refine Finset.disjoint_left.mpr fun b hi hj ↦ ?_
    exact Set.disjoint_left.mp (hDis h) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  let S := {f : Fin (∑ i, p i) ↪ B | ∀ j,
    f j ∈ E ((crossoverWindowFactorialSlotEquiv p).symm j).1}
  have hCount : Fintype.card S = ∏ i, (E i).card.descFactorial (p i) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_windowOrderedEmbeddings p (crossoverWindowFactorialSlotEquiv p) E hE
  have hSlots (f : Fin (∑ i, p i) ↪ B) :
      (fun j ↦ z (f j)) ∈ T ↔ f ∈ S := by
    simp only [T, crossoverWindowFactorialTest, S, Set.mem_ofPred_eq, E, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hSum : (∑ f : Fin (∑ i, p i) ↪ B, F (fun j ↦ z (f j))) =
      (Fintype.card S : ℝ≥0∞) := by
    calc
      _ = ∑ _f ∈ (Finset.univ.filter (fun f : Fin (∑ i, p i) ↪ B ↦ f ∈ S)), (1 : ℝ≥0∞) := by
        rw [Finset.sum_filter]
        simp only [F, Set.indicator, hSlots, Pi.one_apply]
      _ = _ := by
        rw [Finset.sum_const, nsmul_one]
        exact_mod_cast (Fintype.card_subtype (fun f ↦ f ∈ S)).symm
  change ENNReal.ofReal (crossoverMixedCountFactorial p (fun i ↦ scaledBandWindowCount s a (D i) X)) =
    ∑ f : Fin (∑ i, p i) ↪ B, F (fun j ↦ z (f j))
  rw [hSum, hCount]
  have hEq (i : I) : scaledBandWindowCount s a (D i) X = (E i).card := rfl
  simp only [crossoverMixedCountFactorial, hEq, ← Nat.cast_prod, ENNReal.ofReal_natCast]

end NHBandPoisson
