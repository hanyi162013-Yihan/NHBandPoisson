module

public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Inserting a variable-dimension subsequence into a full dimension sequence -/

@[expose] public section
noncomputable section
open Filter Topology
namespace PeriodicBands

def dependentSequenceInsertion {A : ℕ → Type*} (g : ℕ → ℕ)
    (v : (k : ℕ) → A (g k)) (fallback : (N : ℕ) → A N) (N : ℕ) : A N := by
  classical
  exact if h : ∃ k, g k = N then h.choose_spec ▸ v h.choose else fallback N

theorem dependent_sequence_insertion_at {A : ℕ → Type*} (g : ℕ → ℕ)
    (hg : Function.Injective g) (v : (k : ℕ) → A (g k)) (fallback : (N : ℕ) → A N) (k : ℕ) :
    dependentSequenceInsertion g v fallback (g k) = v k := by
  classical
  unfold dependentSequenceInsertion
  split_ifs with h
  · have he : h.choose = k := hg h.choose_spec
    have aux (j k : ℕ) (e : g j = g k) (hjk : j = k) : e ▸ v j = v k := by
      subst k
      rfl
    exact aux _ _ _ he
  · exact (h ⟨k, rfl⟩).elim

theorem dependent_sequence_insertion_property {A : ℕ → Type*} (g : ℕ → ℕ)
    (v : (k : ℕ) → A (g k)) (fallback : (N : ℕ) → A N)
    (P : (N : ℕ) → A N → Prop) (hv : ∀ k, P (g k) (v k))
    (hf : ∀ N, P N (fallback N)) :
    ∀ N, P N (dependentSequenceInsertion g v fallback N) := by
  classical
  intro N
  unfold dependentSequenceInsertion
  split_ifs with h
  · have aux {m n : ℕ} (e : m = n) (a : A m) (ha : P m a) : P n (e ▸ a) := by
      cases e
      exact ha
    exact aux h.choose_spec _ (hv h.choose)
  · exact hf N

theorem dependent_sequence_insertion_relation {A B : ℕ → Type*} (g : ℕ → ℕ)
    (v : (k : ℕ) → A (g k)) (fallback : (N : ℕ) → A N)
    (w : (k : ℕ) → B (g k)) (other : (N : ℕ) → B N)
    (P : (N : ℕ) → A N → B N → Prop) (hv : ∀ k, P (g k) (v k) (w k))
    (hf : ∀ N, P N (fallback N) (other N)) :
    ∀ N, P N (dependentSequenceInsertion g v fallback N)
      (dependentSequenceInsertion g w other N) := by
  classical
  intro N
  unfold dependentSequenceInsertion
  split_ifs with h
  · have aux {m n : ℕ} (e : m = n) (a : A m) (b : B m) (ha : P m a b) :
        P n (e ▸ a) (e ▸ b) := by
      cases e
      exact ha
    exact aux h.choose_spec _ _ (hv h.choose)
  · exact hf N

theorem dependent_sequence_insertion_tendsto {g : ℕ → ℕ} (hg : StrictMono g)
    (v fallback : ℕ → ℝ) {a : ℝ} (hv : Tendsto v atTop (nhds a))
    (hf : Tendsto fallback atTop (nhds a)) :
    Tendsto (dependentSequenceInsertion (A := fun _ => ℝ) g v fallback) atTop (nhds a) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp hv).1 b hb)
    filter_upwards [eventually_ge_atTop (g k₀), (tendsto_order.mp hf).1 b hb] with N hN hfb
    unfold dependentSequenceInsertion
    split_ifs with h
    · have hk : k₀ ≤ h.choose := by
        by_contra hlt
        have := hg (Nat.lt_of_not_ge hlt)
        omega
      have hvb := hk₀ h.choose hk
      simpa only [eq_rec_constant] using hvb
    · exact hfb
  · intro b hb
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp hv).2 b hb)
    filter_upwards [eventually_ge_atTop (g k₀), (tendsto_order.mp hf).2 b hb] with N hN hfb
    unfold dependentSequenceInsertion
    split_ifs with h
    · have hk : k₀ ≤ h.choose := by
        by_contra hlt
        have := hg (Nat.lt_of_not_ge hlt)
        omega
      have hvb := hk₀ h.choose hk
      simpa only [eq_rec_constant] using hvb
    · exact hfb

end PeriodicBands
