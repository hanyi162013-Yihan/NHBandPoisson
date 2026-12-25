module

public import PeriodicBands.OriginalAnnealedCircularCalibration
public import PeriodicBands.DependentSequenceInsertion
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Circular permanent calibration uniformly over all dimensions -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4 Filter
open scoped BigOperators Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

structure StochasticProfileAt (N : ℕ) where
  S : Profile (Fin (N + 1))
  nonneg : ∀ i j, 0 ≤ S i j
  rows : ∀ i, ∑ j, S i j = 1
  cols : ∀ j, ∑ i, S i j = 1

def uniformStochasticProfileAt (N : ℕ) : StochasticProfileAt N where
  S := fun _ _ => 1 / (N + 1 : ℝ)
  nonneg := fun _ _ => by positivity
  rows := fun _ => by simp [Finset.sum_const, nsmul_eq_mul]; field_simp
  cols := fun _ => by simp [Finset.sum_const, nsmul_eq_mul]; field_simp

theorem stochastic_profile_small_entry_dimension {N k : ℕ} (P : StochasticProfileAt N)
    (hBound : ∀ i j, P.S i j ≤ 1 / (k + 1 : ℝ)) : k ≤ N := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hBound (0 : Fin (N + 1)) j)
  rw [P.rows] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (k + 1 : ℝ) ≤ N + 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp
      (show (1 : ℝ) ≤ (N + 1 : ℕ) / (k + 1 : ℝ) by simpa only [mul_one_div] using h)
    simpa only [one_mul, Nat.cast_add, Nat.cast_one] using this
  have hNat : k + 1 ≤ N + 1 := by exact_mod_cast h'
  omega

theorem uniform_stochastic_permanent_circular_calibration (R : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) (P : StochasticProfileAt N),
      (∀ i j, P.S i j ≤ η) →
      (∫ z in Metric.closedBall (0 : ℂ) R,
        |permanentPressure P.S (fun _ => 0) z - horizontalEllipticPotential 0 z|) < δ := by
  classical
  intro δ hδ
  by_contra h
  push_neg at h
  have hBad (k : ℕ) := h (1 / (k + 1 : ℝ)) (by positivity)
  choose N P hBound hFail using hBad
  have hNk (k : ℕ) : k ≤ N k := stochastic_profile_small_entry_dimension (P k) (hBound k)
  obtain ⟨φ, hφ, hg⟩ := strictMono_subseq_of_id_le hNk
  let g := N ∘ φ
  let Q := dependentSequenceInsertion g (fun k => P (φ k)) uniformStochasticProfileAt
  let ε := dependentSequenceInsertion (A := fun _ => ℝ) g
    (fun k => 1 / (φ k + 1 : ℝ)) (fun n => 1 / (n + 1 : ℝ))
  let S : GeneralProfileSequence := ⟨fun n => (Q n).S, fun n => (Q n).nonneg⟩
  have hEntry : ∀ n i j, S.S n i j ≤ ε n := by
    exact dependent_sequence_insertion_relation (B := fun _ => ℝ) g (fun k => P (φ k)) uniformStochasticProfileAt
      (fun k => 1 / (φ k + 1 : ℝ)) (fun n => 1 / (n + 1 : ℝ))
      (fun _ q e => ∀ i j, q.S i j ≤ e) (fun k => hBound (φ k)) (fun _ _ _ => le_rfl)
  have hε : Tendsto ε atTop (nhds 0) := dependent_sequence_insertion_tendsto hg _ _
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hLimit := stochastic_permanent_circular_local_L1 S ⟨ε, hEntry, hε⟩
    (fun n => (Q n).rows) (fun n => (Q n).cols) R
  have hSub := hLimit.comp hg.tendsto_atTop
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hSub).2 δ hδ).exists
  have hQ : Q (g k) = P (φ k) := dependent_sequence_insertion_at g hg.injective
    (fun k => P (φ k)) uniformStochasticProfileAt k
  change (∫ z in Metric.closedBall (0 : ℂ) R,
    |permanentPressure (Q (g k)).S (fun _ => 0) z - horizontalEllipticPotential 0 z|) < δ at hk
  rw [hQ] at hk
  exact (not_lt_of_ge (hFail (φ k))) hk

end PeriodicBands
