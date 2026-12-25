module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! Measurability of counts of zeros satisfying an open regularity condition
in a bounded region. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

private theorem eventually_one_div_nat_add_one_le {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ x := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hx
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (one_div_le_one_div_of_le (by positivity) ?_).trans hm.le
  have hnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For a continuous equation and strict continuous inequality, counting
their simultaneous solutions in a compact ambient set is Borel. -/
theorem measurable_encard_of_continuous_equation {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (K : Set ℂ) (hK : IsCompact K)
    {F : X × ℂ → ℂ} {G : X × ℂ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Measurable (fun x : X ↦ ({z : ℂ | z ∈ K ∧ F (x,z) = 0 ∧ 0 < G (x,z)} : Set ℂ).encard) := by
  classical
  let S (x : X) := {z : ℂ | z ∈ K ∧ F (x,z) = 0 ∧ 0 < G (x,z)}
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hT (k : ℕ) : MeasurableSet {x : X | (k : ℕ∞) ≤ (S x).encard} := by
    let ε (m : ℕ) : ℝ := 1 / ((m : ℝ)+1)
    let B (m : ℕ) : Set (X × (Fin k → K)) := {p |
      (∀ j, F (p.1,p.2 j) = 0 ∧ ε m ≤ G (p.1,p.2 j)) ∧
        (∀ j l, j ≠ l → ε m ≤ dist (p.2 j : ℂ) (p.2 l))}
    have hC (m : ℕ) : IsClosed (B m) := by
      have h₁ (j : Fin k) :
          Continuous (fun p : X × (Fin k → K) ↦ (p.1, ((p.2 j : K) : ℂ))) :=
        continuous_fst.prodMk (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))
      have h₂ (j l : Fin k) : Continuous
          (fun p : X × (Fin k → K) ↦ dist (p.2 j : ℂ) (p.2 l)) :=
        (continuous_snd.comp (h₁ j)).dist (continuous_snd.comp (h₁ l))
      have he : B m =
          (⋂ j : Fin k, {p | F (p.1,p.2 j) = 0} ∩ {p | ε m ≤ G (p.1,p.2 j)}) ∩
            ⋂ (j : Fin k) (l : Fin k) (_ : j ≠ l), {p | ε m ≤ dist (p.2 j : ℂ) (p.2 l)} := by
        ext p
        simp [B]
      rw [he]
      exact (isClosed_iInter fun j ↦ (isClosed_eq (hF.comp (h₁ j)) continuous_const).inter
        (isClosed_le continuous_const (hG.comp (h₁ j)))).inter
        (isClosed_iInter fun j ↦ isClosed_iInter fun l ↦ isClosed_iInter
          fun _ ↦ isClosed_le continuous_const (h₂ j l))
    have he : {x : X | (k : ℕ∞) ≤ (S x).encard} = ⋃ m, Prod.fst '' B m := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,hInj⟩ := (le_encard_iff_exists_fin_injective (S x) k).mp hx
        let q (j : Fin k) : K := ⟨z j, (hz j).1⟩
        have h₁ : ∀ᶠ m in atTop, ∀ j : Fin k, ε m ≤ G (x,z j) :=
          Filter.eventually_all.mpr fun j ↦ eventually_one_div_nat_add_one_le (hz j).2.2
        have h₂ : ∀ᶠ m in atTop, ∀ j l : Fin k, j ≠ l → ε m ≤ dist (z j) (z l) := by
          apply Filter.eventually_all.mpr
          intro j
          apply Filter.eventually_all.mpr
          intro l
          by_cases h : j = l
          · exact Filter.Eventually.of_forall (fun _ e ↦ (e h).elim)
          · exact (eventually_one_div_nat_add_one_le (dist_pos.mpr (hInj.ne h))).mono
              (fun _ hm _ ↦ hm)
        obtain ⟨m,hm₁,hm₂⟩ := (h₁.and h₂).exists
        exact mem_iUnion.mpr ⟨m,⟨(x,q),⟨fun j ↦ ⟨(hz j).2.1,hm₁ j⟩,hm₂⟩,rfl⟩⟩
      · intro hx
        obtain ⟨m,⟨⟨x',q⟩,hm,he⟩⟩ := mem_iUnion.mp hx
        change x' = x at he
        subst x'
        have hε : 0 < ε m := by unfold ε; positivity
        apply (le_encard_iff_exists_fin_injective (S x) k).mpr
        refine ⟨fun j ↦ q j, fun j ↦ ⟨(q j).property,(hm.1 j).1,hε.trans_le (hm.1 j).2⟩,?_⟩
        intro j l h
        by_contra hne
        exact (dist_pos.mp (hε.trans_le (hm.2 j l hne))) h
    rw [he]
    exact MeasurableSet.iUnion fun m ↦
      (isClosedMap_fst_of_compactSpace _ (hC m)).measurableSet
  apply ENat.measurable_iff.mpr
  intro n
  change MeasurableSet {x : X | (S x).encard = n}
  have he : {x : X | (S x).encard = (n : ℕ∞)} =
      {x : X | (n : ℕ∞) ≤ (S x).encard} \ {x : X | (n+1 : ℕ) ≤ (S x).encard} := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, by exact_mod_cast Nat.lt_succ_self n⟩
    · rintro ⟨h₁,h₂⟩
      have hTop : (S x).encard ≠ ⊤ := ne_top_of_lt h₂
      lift (S x).encard to ℕ using hTop with m hm
      exact_mod_cast (show m = n by
        exact Nat.le_antisymm
          (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp h₂)) (ENat.natCast_le_natCast.mp h₁))
  rw [he]
  exact (hT n).diff (hT (n+1))

end NHBandPoisson
