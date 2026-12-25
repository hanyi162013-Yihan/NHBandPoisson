module

public import Mathlib.Probability.Independence.Basic

/-! The finite prefix of an independent sequence is independent
of the remaining sequence. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem iIndepFun_indepFun_nat_split {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} {X : ℕ → Ω → β} (hInd : iIndepFun X μ) (hX : ∀ k, Measurable (X k)) (N : ℕ) :
    IndepFun (fun ω (i : Fin N) ↦ X i.val ω) (fun ω (k : ℕ) ↦ X (k+N) ω) μ := by
  let S : Set ℕ := Iio N
  let T : Set ℕ := Ici N
  have hDis : Disjoint S T := disjoint_left.mpr fun k hk hK ↦
    (not_lt_of_ge (show N ≤ k from hK)) (show k < N from hk)
  let P (x : S → β) (i : Fin N) := x ⟨i.val,i.isLt⟩
  let Q (x : T → β) (k : ℕ) := x ⟨k+N,Nat.le_add_left N k⟩
  have hP : Measurable P := Measurable.of_eval fun i ↦
    (measurable_pi_apply (⟨i.val,i.isLt⟩ : S) : Measurable (fun x : S → β ↦ x ⟨i.val,i.isLt⟩))
  have hQ : Measurable Q := Measurable.of_eval fun k ↦
    (measurable_pi_apply (⟨k+N,Nat.le_add_left N k⟩ : T) :
      Measurable (fun x : T → β ↦ x ⟨k+N,Nat.le_add_left N k⟩))
  exact (hInd.indepFun_set S T hDis hX).comp hP hQ

end NHBandPoisson
