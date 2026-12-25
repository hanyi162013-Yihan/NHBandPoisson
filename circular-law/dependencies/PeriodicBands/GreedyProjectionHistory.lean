module

public import PeriodicBands.GreedyProjectionMeasurable
public import PeriodicBands.GreedyDeficitProcess

/-! # The actual orthogonal projection process on finite row histories -/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def greedyProjectionHistory {Ω : Type*} {k : ℕ} (τ : ℝ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) :
    (n : ℕ) → (Fin n → Ω) → EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)
  | 0, _ => 0
  | n + 1, x => greedyProjectionTrial τ
      (greedyProjectionHistory τ row n (finitePrefix x)) (row n (x (Fin.last n)))

def greedyRowRejected {Ω : Type*} {k : ℕ} (τ : ℝ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) (y : Ω) : Bool :=
  decide (‖greedyProjectionResidual (greedyProjectionHistory τ row n x) (row n y)‖ < τ)

def greedyAcceptedCount {Ω : Type*} (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool) :
    (n : ℕ) → (Fin n → Ω) → ℕ
  | 0, _ => 0
  | n + 1, x => if bad n (finitePrefix x) (x (Fin.last n)) then
      greedyAcceptedCount bad n (finitePrefix x) else greedyAcceptedCount bad n (finitePrefix x) + 1

theorem greedyDeficitState_eq_sub_accepted {Ω : Type*} (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool) (n : ℕ) (x : Fin n → Ω) :
    greedyDeficitState k bad n x = k - greedyAcceptedCount bad n x := by
  induction n with
  | zero => simp only [greedyDeficitState, greedyAcceptedCount, Nat.sub_zero]
  | succ n ih =>
    simp only [greedyDeficitState, greedyAcceptedCount]
    split_ifs
    · exact ih (finitePrefix x)
    · rw [ih, Nat.sub_sub]

theorem greedyProjectionHistory_is_projection {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) :
    IsStarProjection (greedyProjectionHistory τ row n x) := by
  induction n with
  | zero => exact IsStarProjection.zero _
  | succ n ih => exact greedyProjectionTrial_is_projection hτ _ (ih _) _

theorem greedyProjectionHistory_trace {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) :
    (greedyProjectionHistory τ row n x).toLinearMap.trace ℂ (EuclideanSpace ℂ (Fin k)) =
      (greedyAcceptedCount (greedyRowRejected τ row) n x : ℂ) := by
  induction n with
  | zero => simp [greedyProjectionHistory, greedyAcceptedCount]
  | succ n ih =>
    rw [greedyProjectionHistory, greedyProjectionTrial_trace hτ, ih]
    simp only [greedyAcceptedCount, greedyRowRejected, decide_eq_true_eq]
    split_ifs <;> simp_all

theorem greedyProjectionHistory_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (τ : ℝ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (hRow : ∀ n, Measurable (row n)) (n : ℕ) :
    Measurable (greedyProjectionHistory τ row n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x : Fin (n + 1) → Ω => greedyProjectionTrial τ
      (greedyProjectionHistory τ row n (finitePrefix x)) (row n (x (Fin.last n))))
    have hPair : Measurable (fun x : Fin (n + 1) → Ω =>
        (greedyProjectionHistory τ row n (finitePrefix x), row n (x (Fin.last n)))) :=
      ((ih.comp (finitePrefix_measurable n)).prodMk ((hRow n).comp (measurable_pi_apply _)))
    have h := (greedyProjectionTrial_measurable k τ).comp hPair
    exact h

theorem greedyRowRejected_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (τ : ℝ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (hRow : ∀ n, Measurable (row n)) (n : ℕ) :
    Measurable (fun z : (Fin n → Ω) × Ω => greedyRowRejected τ row n z.1 z.2) := by
  have hPair : Measurable (fun z : (Fin n → Ω) × Ω =>
      (greedyProjectionHistory τ row n z.1, row n z.2)) :=
    ((greedyProjectionHistory_measurable τ row hRow n).comp measurable_fst).prodMk
      ((hRow n).comp measurable_snd)
  have hRes : Measurable (fun z : (Fin n → Ω) × Ω =>
      greedyProjectionResidual (greedyProjectionHistory τ row n z.1) (row n z.2)) :=
    (greedyProjectionResidual_continuous k).measurable.comp hPair
  have hEq : (fun z : (Fin n → Ω) × Ω => greedyRowRejected τ row n z.1 z.2) =
      (fun z => if ‖greedyProjectionResidual (greedyProjectionHistory τ row n z.1) (row n z.2)‖ < τ
        then true else false) := by
    funext z
    unfold greedyRowRejected
    split_ifs with h <;> simp only [h, decide_true, decide_false]
  rw [hEq]
  exact Measurable.ite (measurableSet_lt hRes.norm measurable_const) measurable_const measurable_const

end PeriodicBands
