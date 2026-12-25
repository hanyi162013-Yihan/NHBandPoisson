module

public import NHBandPoisson.GrowingDensityPinnedMarkedCoefficient
public import NHBandPoisson.KernelFullTableWeight

/-! Normalize each outward-marked full table by the independent
Poisson and multinomial reference weights. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def growingDensityPinnedForcedCapacity (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (i : Fin (n+1)) : ℕ := W-if i=r ∧ transverse=true then 2 else 1

theorem prod_growingDensityPinnedForced_choose_factorial (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) :
    (∏ b, ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ))*
      (∏ b, ((W-1-l b).factorial:ℝ)) =
    (∏ b, (((W-1).factorial:ℝ)/(l b).factorial))*
      growingDensityPinnedReferenceBranchFactor W r transverse (growingDensityPinnedTableCapacity W r l) := by
  let P (b : Fin (n+1)) := ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ)*
    ((W-1-l b).factorial:ℝ)
  let Q (b : Fin (n+1)) := ((W-1).factorial:ℝ)/(l b).factorial
  rw [← Finset.prod_mul_distrib]
  change (∏ b, P b) = (∏ b, Q b)*_
  rw [Fin.prod_univ_succAbove P r, Fin.prod_univ_succAbove Q r]
  have hOff : (∏ b : Fin n, P (r.succAbove b)) = ∏ b : Fin n, Q (r.succAbove b) := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hb : r.succAbove b ≠ r := Fin.succAbove_ne r b
    simpa only [P, Q, growingDensityPinnedForcedCapacity, hb, false_and, ite_false] using
      choose_mul_remaining_factorial (W-1) (l (r.succAbove b)) (hl (r.succAbove b))
  have hPin : P r = Q r*growingDensityPinnedReferenceBranchFactor W r transverse
      (growingDensityPinnedTableCapacity W r l) := by
    cases transverse
    · simpa [P, Q, growingDensityPinnedForcedCapacity, growingDensityPinnedReferenceBranchFactor] using
        choose_mul_remaining_factorial (W-1) (l r) (hl r)
    · have h := choose_omitted_mul_remaining_factorial (W-1) (l r) (by omega) (hl r)
      simpa [P, Q, growingDensityPinnedForcedCapacity, growingDensityPinnedReferenceBranchFactor,
        growingDensityPinnedTableCapacity, show W-1-1=W-2 by omega] using h
  rw [hOff, hPin]
  ring

theorem sum_forced_and_growingDensityPinnedCapacity (hW : 0 < W) (r : Fin (n+1))
    (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) :
    ∑ b, (l b+growingDensityPinnedTableCapacity W r l b) = W*(n+1)-1 := by
  have he (b : Fin (n+1)) : l b+growingDensityPinnedTableCapacity W r l b = W-(if b=r then 1 else 0) := by
    unfold growingDensityPinnedTableCapacity
    have h := hl b
    split <;> omega
  simp_rw [he]
  rw [Fin.sum_univ_succAbove (fun b : Fin (n+1) ↦ W-(if b=r then 1 else 0)) r]
  simp_rw [ite_eq_right (Fin.succAbove_ne r _), Nat.sub_zero]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  rw [Nat.mul_comm n W, Nat.mul_succ]
  omega

theorem growingDensityPinnedMarkedCellProduct_eq_normalized (hW : 0 < W)
    (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n) (x : KernelFullTable n) :
    growingDensityPinnedMarkedCellProduct r κ x.2 = (W:ℝ)^n *
      ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ x e := by
  unfold growingDensityPinnedMarkedCellProduct growingDensityPinnedFixedSignMarkFactor
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm ((W:ℝ)^n), div_mul_cancel₀ _ (by positivity)]

theorem growingDensityPinnedFullTableWeight_eq_reference (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1)
    (κ : OpenPathEdgeAssignment n) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (hs : ∀ b j, ¬OpenAdjacent b j → B b j=0) :
    let A := growingDensityPinnedTableCapacity W r l
    let T := kernelTransverseCapacity W l
    (∏ b, ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ))*
      (3*(W:ℝ)*q)^(∑ b, l b)*tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B =
      kernelReferenceConstant W n q*growingDensityPinnedReferenceBranchFactor W r transverse A*
        growingDensityPinnedTableReferenceWeight W r q ⟨l,B⟩*
        ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ ⟨l,B⟩ e := by
  intro A T
  let t := (W:ℝ)*q
  let C : ℝ := ∏ b, ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ)
  let f : ℝ := ((W-1).factorial:ℝ)^(n+1)
  let L : ℝ := ∏ b, ((l b).factorial:ℝ)
  let R : ℝ := ∏ b, ((A b).factorial:ℝ)
  let U : ℝ := ∏ b, ((T b).factorial:ℝ)
  let D : ℝ := ∏ p : Fin (n+1) × Fin (n+1), ((B p.1 p.2).factorial:ℝ)
  let E : ℝ := (Real.exp t)^(n+1)*(3:ℝ)^(W*(n+1)-1)
  let η := growingDensityPinnedReferenceBranchFactor W r transverse A
  let π := growingDensityPinnedTableReferenceWeight W r q ⟨l,B⟩
  let M := ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ ⟨l,B⟩ e
  let X := (3*t)^(∑ b, l b)
  have hF : C*U = f/L*η := by
    change (∏ b, ((growingDensityPinnedForcedCapacity W r transverse b).choose (l b):ℝ))*
      (∏ b, ((W-1-l b).factorial:ℝ)) = _
    rw [prod_growingDensityPinnedForced_choose_factorial hW r transverse l hl,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hE : X/L*(R/D) = E*π := by
    have h := prod_kernelAllocationWeight_eq_reference t l A B hs
    simp_rw [Finset.prod_mul_distrib, Finset.prod_div_distrib] at h
    rw [Finset.prod_pow_eq_pow_sum,
      ← Fintype.prod_prod_type (fun p : Fin (n+1) × Fin (n+1) ↦ ((B p.1 p.2).factorial:ℝ)),
      sum_forced_and_growingDensityPinnedCapacity (by omega : 0 < W) r l hl] at h
    exact h
  have hM := growingDensityPinnedMarkedCellProduct_eq_normalized (show 0<W by omega) r κ (⟨l,B⟩ : KernelFullTable n)
  change growingDensityPinnedMarkedCellProduct r κ B = (W:ℝ)^n*M at hM
  rw [hM]
  change C*(3*(W:ℝ)*q)^(∑ b, l b)*(R*U/D)*((W:ℝ)^n*M) =
    (f*(Real.exp t)^(n+1)*(3:ℝ)^(W*(n+1)-1)*(W:ℝ)^n)*η*π*M
  rw [show (3:ℝ)*W*q=3*t by unfold t; ring]
  change C*X*(R*U/D)*((W:ℝ)^n*M) = _
  calc
    _ = (C*U)*(X*(R/D))*((W:ℝ)^n*M) := by ring
    _ = f*η*(X/L*(R/D))*((W:ℝ)^n*M) := by rw [hF]; ring
    _ = _ := by rw [hE]; unfold E; ring

end NHBandPoisson
