module

public import PeriodicBands.IndependentColumnRestriction
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset

/-! # Simultaneous minor control on every support of the prescribed size -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def ColumnSupport (w k : ℕ) := {s : Finset (Fin w) // s.card = k}

instance columnSupportFintype (w k : ℕ) : Fintype (ColumnSupport w k) := by
  unfold ColumnSupport
  exact Fintype.ofFinite _

def ColumnSupport.embedding {w k : ℕ} (s : ColumnSupport w k) : Fin k ↪o Fin w :=
  s.val.orderEmbOfFin s.property

theorem columnSupport_card (w k : ℕ) : Fintype.card (ColumnSupport w k) = w.choose k := by
  classical
  let e : ColumnSupport w k ≃ ((Finset.univ : Finset (Fin w)).powersetCard k) :=
    Equiv.subtypeEquivRight (fun s => by simp)
  have h := Fintype.card_congr e
  simpa only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using h

theorem FixedEntryConcentration.original_all_support_minors_bound
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (tags : ℕ → Fin w → F)
    (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, ell ≤ θ n j) (D : ℕ → Fin w → ℂ) (m : ℕ) :
    (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ∃ s : ColumnSupport w k, ¬HasLargeRowMinor (δ / ((k : ℝ) * Real.sqrt w))
        (fun i j => ((θ i.val (s.embedding j) * x i (s.embedding j) / Real.sqrt w : ℝ) : ℂ) +
          D i.val (s.embedding j))} ≤
      (w.choose k : ℝ) *
        (Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
          Real.exp (-Real.log (greedyExponentialParameter p) * m)) := by
  classical
  let ν := Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))
  let E : ColumnSupport w k → Set (Fin (k + m) → Fin w → ℝ) := fun s =>
    {x | ¬HasLargeRowMinor (δ / ((k : ℝ) * Real.sqrt w))
      (fun i j => ((θ i.val (s.embedding j) * x i (s.embedding j) / Real.sqrt w : ℝ) : ℂ) +
        D i.val (s.embedding j))}
  have hEach (s : ColumnSupport w k) := hSmall.original_fixed_support_minor_exponential hδ hp hp1
    hk hw tags θ hθ D m s.embedding s.embedding.injective
  change ν.real {x | ∃ s, x ∈ E s} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ColumnSupport w k))) (fun s _ => hEach s)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, columnSupport_card] using h

end PeriodicBands
