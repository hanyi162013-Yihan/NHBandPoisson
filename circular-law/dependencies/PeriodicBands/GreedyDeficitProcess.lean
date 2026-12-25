module

public import PeriodicBands.GreedyDeficitStep
public import PeriodicBands.FinitePrefixSampling

/-! # A finite greedy deficit process on the actual independent row product

The rejection decision may depend measurably on every previously revealed
row. No independence between decisions is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

def greedyDeficitState {Ω : Type*} (k : ℕ) (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool) :
    (n : ℕ) → (Fin n → Ω) → ℕ
  | 0, _ => k
  | n + 1, x => if bad n (finitePrefix x) (x (Fin.last n)) then
      greedyDeficitState k bad n (finitePrefix x) else greedyDeficitState k bad n (finitePrefix x) - 1

theorem greedyDeficitState_le_initial {Ω : Type*} (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool) (n : ℕ) (x : Fin n → Ω) :
    greedyDeficitState k bad n x ≤ k := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [greedyDeficitState]
    split_ifs
    · exact ih (finitePrefix x)
    · exact (Nat.sub_le _ _).trans (ih (finitePrefix x))

theorem finitePrefix_measurable {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    Measurable (finitePrefix (Ω := Ω) (n := n)) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem greedyDeficitState_measurable {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool)
    (hBad : ∀ n, Measurable (fun z : (Fin n → Ω) × Ω => bad n z.1 z.2)) (n : ℕ) :
    Measurable (greedyDeficitState k bad n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hPair : Measurable (prefixLastPair (Ω := Ω) (n := n)) :=
      (finitePrefix_measurable n).prodMk (measurable_pi_apply _)
    have hDecision := (hBad n).comp hPair
    have hPrevious := ih.comp (finitePrefix_measurable n)
    apply Measurable.ite (measurableSet_eq_fun hDecision measurable_const)
    · exact hPrevious
    · exact (measurable_of_countable (fun d : ℕ => d - 1)).comp hPrevious

theorem greedyDeficitState_potential_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool)
    (hBad : ∀ n, Measurable (fun z : (Fin n → Ω) × Ω => bad n z.1 z.2))
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : 1 ≤ t) (htp : t * p < 1) (n : ℕ) :
    Integrable (fun x => greedyDeficitPotential p t (greedyDeficitState k bad n x))
      (Measure.pi (fun j : Fin n => μ j.val)) := by
  let C := Real.exp ((t / (1 - t * p)) * (p / (1 - p)))
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hMeas : Measurable (fun x => greedyDeficitPotential p t (greedyDeficitState k bad n x)) :=
    (measurable_of_countable (greedyDeficitPotential p t)).comp (greedyDeficitState_measurable k bad hBad n)
  apply (MemLp.of_bound (p := (1 : ENNReal)) hMeas.aestronglyMeasurable (C * t ^ k) ?_).integrable (by norm_num)
  apply ae_of_all
  intro x
  have hBounds := greedyDeficitPotential_bounds hp0 hp1 ht0 htp (greedyDeficitState k bad n x)
  rw [Real.norm_eq_abs, abs_of_nonneg hBounds.1]
  apply hBounds.2.trans
  apply (greedyDeficitMajorant_upper_bound hp0 hp1 ht0 htp _).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (greedyDeficitState_le_initial k bad n x)) hC

end PeriodicBands
