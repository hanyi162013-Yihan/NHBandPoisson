module

public import NHBandPoisson.CrossoverFrameCubicRowClassification

/-! Nonzero complex Gaussian pairings have zero total phase charge.
In a balanced cubic every remaining factor in a linear contraction
is therefore diagonal. -/

@[expose] public noncomputable section

namespace NHBandPoisson

local notation "C[" k "]" => GinibreHermitianComponent k
local notation "I[" k "]" => Fin 2 × C[k]

def crossoverFrameComplexPairMatch {k : ℕ} : C[k] → C[k] → ℂ
  | .inl i, .inl j => if i = j then 1 else 0
  | .inr (.inl p), .inr (.inr q) => if p = q then 1 else 0
  | .inr (.inr p), .inr (.inl q) => if p = q then 1 else 0
  | _, _ => 0

def crossoverFrameComplexPairCovariance {k : ℕ} (v : Fin 2 → Fin 2 → ℝ)
    (a b : I[k]) : ℂ :=
  (v a.1 b.1 : ℂ) * crossoverFrameComplexPairMatch a.2 b.2

theorem crossoverFrameComplexPairMatch_charge_zero {k : ℕ} {a b : C[k]}
    (h : crossoverFrameComplexPairMatch a b ≠ 0) (i : Fin k) :
    crossoverShearCharge (crossoverFrameComplexComponentEdge a) i +
      crossoverShearCharge (crossoverFrameComplexComponentEdge b) i = 0 := by
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  all_goals simp only [crossoverFrameComplexPairMatch, ne_self_iff_false] at h
  · unfold crossoverFrameComplexComponentEdge crossoverShearCharge
    change ((if a = i then 1 else 0) - (if a = i then 1 else 0)) +
      ((if b = i then 1 else 0) - (if b = i then 1 else 0)) = (0 : ℤ)
    ring
  all_goals
    have he : a = b := by by_contra hn; exact h (ite_eq_right hn)
    subst b
    unfold crossoverFrameComplexComponentEdge crossoverShearCharge
    exact (sub_add_sub_cancel _ _ _).trans (sub_self _)

theorem crossoverFrameComplexPairCovariance_charge_zero {k : ℕ}
    (v : Fin 2 → Fin 2 → ℝ) {a b : I[k]} (h : crossoverFrameComplexPairCovariance v a b ≠ 0)
    (i : Fin k) :
    crossoverShearCharge (crossoverFrameComplexComponentEdge a.2) i +
      crossoverShearCharge (crossoverFrameComplexComponentEdge b.2) i = 0 :=
  crossoverFrameComplexPairMatch_charge_zero (fun he ↦ h (by simp [crossoverFrameComplexPairCovariance, he])) i

private theorem exists_diagonal_of_all_charge_zero {k : ℕ} (a : C[k])
    (h : ∀ i : Fin k, crossoverShearCharge (crossoverFrameComplexComponentEdge a) i = 0) :
    ∃ j, a = .inl j := by
  rcases a with j | (p | p)
  · exact ⟨j, rfl⟩
  · have hp := h p.1
    change crossoverShearCharge (p.1, p.2.val) p.1 = 0 at hp
    have he := (crossoverShearCharge_eq_one_iff (p.1, p.2.val) p.1).2 ⟨rfl, p.2.property.ne.symm⟩
    omega
  · have hp := h p.2.val
    change crossoverShearCharge (p.2.val, p.1) p.2.val = 0 at hp
    have he := (crossoverShearCharge_eq_one_iff (p.2.val, p.1) p.2.val).2 ⟨rfl, p.2.property.ne⟩
    omega

theorem crossoverFrameCubicBalanced_pairing_remaining_diagonal {k : ℕ}
    (r : Fin 3 → I[k+1]) (h : crossoverFrameCubicBalanced r) (v : Fin 2 → Fin 2 → ℝ)
    (hp : crossoverFrameComplexPairCovariance v (r 0) (r 1) ≠ 0) :
    ∃ j, (r 2).2 = .inl j := by
  apply exists_diagonal_of_all_charge_zero
  intro i
  have hSum := (crossoverFrameCubicBalanced_iff_charge_zero r).mp h i
  have hPair := crossoverFrameComplexPairCovariance_charge_zero v hp i
  omega

end NHBandPoisson
