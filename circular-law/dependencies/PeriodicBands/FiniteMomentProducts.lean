module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Finite products preserve all finite natural Lp moments without any independence hypothesis -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem ennreal_holder_double_nat (p : ℕ) :
    ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
  constructor
  by_cases hp : p = 0
  · simp [hp]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp [hp]) (by simp [hp])).mp
  rw [ENNReal.toReal_add (by simp [hp]) (by simp [hp])]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, Nat.cast_mul]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  field_simp [hpR]
  <;> ring

theorem all_nat_memLp_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : ∀ p : ℕ, MemLp f (p : ℝ≥0∞) μ) (hg : ∀ p : ℕ, MemLp g (p : ℝ≥0∞) μ) :
    ∀ p : ℕ, MemLp (fun x => f x * g x) (p : ℝ≥0∞) μ := by
  intro p
  letI := ennreal_holder_double_nat p
  exact (hf (2 * p)).fun_mul (hg (2 * p))

theorem all_nat_memLp_finset_product {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : Finset ι) (f : ι → Ω → ℂ)
    (hf : ∀ i ∈ S, ∀ p : ℕ, MemLp (f i) (p : ℝ≥0∞) μ) :
    ∀ p : ℕ, MemLp (fun x => ∏ i ∈ S, f i x) (p : ℝ≥0∞) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (fun p : ℕ => (memLp_const (1 : ℂ) : MemLp (fun _ : Ω => (1 : ℂ)) (p : ℝ≥0∞) μ))
  | @insert i S hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hRest := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi] using all_nat_memLp_mul hfi hRest

end PeriodicBands
