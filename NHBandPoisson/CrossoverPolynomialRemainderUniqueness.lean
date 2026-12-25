module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-! A real polynomial that vanishes to order n along positive
arguments has zero coefficients in every degree below n. -/

@[expose] public noncomputable section

open Filter Set Polynomial Asymptotics
open scoped Topology

namespace NHBandPoisson

theorem coeff_eq_zero_of_polynomial_eval_isBigO_pow (P : Polynomial ℝ) (n : ℕ)
    (h : (fun t : ℝ ↦ P.eval t) =O[𝓝[Set.Ioi 0] 0] (fun t : ℝ ↦ t ^ n)) :
    ∀ j < n, P.coeff j = 0 := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have hPow : Tendsto (fun t : ℝ ↦ t ^ (n + 1)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have hC : Continuous (fun t : ℝ ↦ t ^ (n + 1)) := continuous_id.pow _
      have hT : Tendsto (fun t : ℝ ↦ t ^ (n + 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (n + 1))) :=
        hC.continuousAt.tendsto
      simpa only [zero_pow (Nat.succ_ne_zero n)] using hT.mono_left nhdsWithin_le_nhds
    have hEval : Tendsto (fun t : ℝ ↦ P.eval t) (𝓝[Set.Ioi 0] 0) (𝓝 (P.eval 0)) :=
      P.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hP₀ : P.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact tendsto_nhds_unique hEval (h.trans_tendsto hPow)
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hP₀
    have hNext : (fun t : ℝ ↦ Q.eval t) =O[𝓝[Set.Ioi 0] 0] (fun t ↦ t ^ n) := by
      obtain ⟨c, hC⟩ := h.isBigOWith
      refine IsBigO.of_bound c ?_
      filter_upwards [hC.bound, self_mem_nhdsWithin] with t ht ht₀
      have htpos : 0 < t := ht₀
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_X, norm_mul, pow_succ, norm_mul] at ht
      have hCancel : ‖t‖ * ‖Q.eval t‖ ≤ ‖t‖ * (c * ‖t ^ n‖) := by
        simpa only [mul_left_comm, mul_comm, mul_assoc] using ht
      exact le_of_mul_le_mul_left hCancel (norm_pos_iff.mpr htpos.ne')
    intro j hj
    cases j with
    | zero => exact hP₀
    | succ j =>
      rw [hQ, Polynomial.coeff_X_mul]
      exact ih Q hNext j (by omega)

end NHBandPoisson
