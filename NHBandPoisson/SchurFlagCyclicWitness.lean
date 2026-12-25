module

public import NHBandPoisson.SchurFlagJacobian
public import Mathlib.Data.Fin.Basic

/-! The cyclic-shift witness for the nonvanishing consecutive eigenvector
minors in Appendix A.1. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {n k : ℕ}

private theorem pow_mod_eq_of_pow_eq_one (z : ℂ) {n : ℕ} (h : z ^ n = 1) (a : ℕ) :
    z ^ (a % n) = z ^ a := by
  calc
    _ = z ^ (a % n) * (z ^ n) ^ (a / n) := by simp [h]
    _ = z ^ (a % n + n * (a / n)) := by rw [pow_add,pow_mul]
    _ = _ := by rw [Nat.mod_add_div]

def schurCyclicShift (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  .of fun i j ↦ if j.val = (i.val + 1) % (n+1) then 1 else 0

def schurCyclicPowerFrame (n : ℕ) (z : Fin k → ℂ) : Matrix (Fin (n+1)) (Fin k) ℂ :=
  .of fun r j ↦ z j ^ r.val

theorem schurCyclicShift_mul_powerFrame (z : Fin k → ℂ) (hz : ∀ j, z j ^ (n+1) = 1) :
    schurCyclicShift n * schurCyclicPowerFrame n z =
      schurCyclicPowerFrame n z * Matrix.diagonal z := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_diagonal]
  let a : Fin (n+1) := ⟨(i.val+1) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  rw [Finset.sum_eq_single a]
  · change (if a.val = (i.val+1) % (n+1) then (1 : ℂ) else 0) * z j ^ a.val =
        z j ^ i.val * z j
    simp only [a,ite_true,one_mul]
    rw [pow_mod_eq_of_pow_eq_one _ (hz j),pow_succ]
  · intro b _ hb
    have he : b.val ≠ (i.val + 1) % (n+1) := fun h ↦ hb (Fin.ext h)
    simp [schurCyclicShift,he]
  · simp

def schurCyclicConsecutiveMinor (s : Fin (n+1)) (hk : k ≤ n+1) (z : Fin k → ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  (schurCyclicPowerFrame n z).submatrix (fun i ↦ s + Fin.castLE hk i) id

theorem schurCyclicConsecutiveMinor_eq_vandermonde
    (s : Fin (n+1)) (hk : k ≤ n+1) (z : Fin k → ℂ) (hz : ∀ j, z j ^ (n+1) = 1) :
    schurCyclicConsecutiveMinor s hk z =
      (Matrix.vandermonde z)ᵀ * Matrix.diagonal (fun j ↦ z j ^ s.val) := by
  ext i j
  rw [Matrix.mul_diagonal]
  change z j ^ ((s.val+i.val) % (n+1)) = z j ^ i.val * z j ^ s.val
  rw [pow_mod_eq_of_pow_eq_one _ (hz j),pow_add,mul_comm]

theorem det_schurCyclicConsecutiveMinor_ne_zero
    (s : Fin (n+1)) (hk : k ≤ n+1) (z : Fin k → ℂ)
    (hz : ∀ j, z j ^ (n+1) = 1) (hi : Function.Injective z) :
    (schurCyclicConsecutiveMinor s hk z).det ≠ 0 := by
  rw [schurCyclicConsecutiveMinor_eq_vandermonde s hk z hz,Matrix.det_mul,
    Matrix.det_transpose,Matrix.det_diagonal]
  refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hi) ?_
  refine Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ ?_)
  intro h
  have hp := hz j
  rw [h,zero_pow (Nat.succ_ne_zero _)] at hp
  exact zero_ne_one hp

end NHBandPoisson
