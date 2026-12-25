module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Basic

/-! Entrywise perturbations of a fixed-rank matrix control its determinant,
with a bound uniform over all entries. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem norm_prod_sub_prod_le {I : Type*} (s : Finset I) (a b : I → ℂ)
    (C e : ℝ) (hC : 1≤C) (he : 0≤e)
    (ha : ∀ i ∈ s, ‖a i‖≤C) (hb : ∀ i ∈ s, ‖b i‖≤C)
    (hd : ∀ i ∈ s, ‖a i-b i‖≤e) :
    ‖(∏ i ∈ s, a i)-(∏ i ∈ s, b i)‖ ≤ (s.card:ℝ)*e*C^s.card := by
  classical
  have hC0 := zero_le_one.trans hC
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hea := ha i (Finset.mem_insert_self _ _)
    have heb := hb i (Finset.mem_insert_self _ _)
    have hed := hd i (Finset.mem_insert_self _ _)
    have ih' := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
    let A := ∏ j ∈ s,a j
    let B := ∏ j ∈ s,b j
    have hA : ‖A‖≤ C^s.card := by
      unfold A
      rw [norm_prod]
      calc
        _ ≤ ∏ _ ∈ s, C := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        _ = _ := Finset.prod_const _
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    change ‖a i*A-b i*B‖ ≤ _
    rw [show a i*A-b i*B = (a i-b i)*A+b i*(A-B) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ e*C^s.card + C*((s.card:ℝ)*e*C^s.card) :=
        add_le_add (mul_le_mul hed hA (norm_nonneg _) he)
          (mul_le_mul heb ih' (norm_nonneg _) hC0)
      _ ≤ e*C^(s.card+1) + C*((s.card:ℝ)*e*C^s.card) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hC (Nat.le_succ _)) he) le_rfl
      _ = _ := by rw [Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem norm_det_sub_det_le_of_entries {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (C e : ℝ) (hC : 1≤C) (he : 0≤e)
    (ha : ∀ i j, ‖A i j‖≤C) (hb : ∀ i j, ‖B i j‖≤C)
    (hd : ∀ i j, ‖A i j-B i j‖≤e) :
    ‖A.det-B.det‖ ≤ ((Fintype.card I).factorial:ℝ)*(Fintype.card I:ℝ)*e*C^(Fintype.card I) := by
  classical
  let sign (p : Equiv.Perm I) : ℂ := (↑(Equiv.Perm.sign p : ℤˣ) : ℤ)
  have hnorm (p : Equiv.Perm I) : ‖sign p‖=1 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign p).isUnit with h|h <;> simp [sign,h]
  rw [Matrix.det_apply',Matrix.det_apply',← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (p : Equiv.Perm I) :
      ‖sign p*(∏ j, A (p j) j)-sign p*(∏ j, B (p j) j)‖ ≤
        (Fintype.card I:ℝ)*e*C^(Fintype.card I) := by
    rw [← mul_sub,norm_mul,hnorm,one_mul]
    simpa only [Finset.card_univ] using norm_prod_sub_prod_le Finset.univ
      (fun j ↦ A (p j) j) (fun j ↦ B (p j) j) C e hC he
      (fun j _ ↦ ha (p j) j) (fun j _ ↦ hb (p j) j) (fun j _ ↦ hd (p j) j)
  calc
    _ ≤ ∑ _ : Equiv.Perm I, (Fintype.card I:ℝ)*e*C^(Fintype.card I) :=
      Finset.sum_le_sum (fun p _ ↦ h p)
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul,mul_assoc]

end NHBandPoisson
