module

public import NHBandPoisson.OpenKernelMarkedCoefficient
public import NHBandPoisson.KernelReferenceTableLaw
public import NHBandPoisson.KernelEndpointFactors

/-! Put the exact full-table coefficients into the reference weights of (D.2). -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def kernelReferenceConstant (W n : ℕ) (q : ℝ) : ℝ :=
  ((W-1).factorial : ℝ)^(n+1) * (Real.exp ((W : ℝ)*q))^(n+1) * (3 : ℝ)^(W*(n+1)-1) * (W : ℝ)^n

noncomputable def kernelNormalizedMarkProduct (W : ℕ) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) : ℝ :=
  ∏ e : Fin n, (B (κ.val e) e.castSucc : ℝ)/(W : ℝ)

theorem pathMarkedCellProduct_eq_normalized (hW : 0 < W) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) :
    pathMarkedCellProduct κ B = (W : ℝ)^n * kernelNormalizedMarkProduct W κ B := by
  unfold pathMarkedCellProduct kernelNormalizedMarkProduct
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm ((W : ℝ)^n),
    div_mul_cancel₀ _ (by positivity)]

theorem sum_forced_and_fullCapacity (hW : 0 < W) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) :
    ∑ b, (l b+kernelFullRowCapacity W l b) = W*(n+1)-1 := by
  have he (b : Fin (n+1)) : l b+kernelFullRowCapacity W l b = W - if b=Fin.last n then 1 else 0 := by
    unfold kernelFullRowCapacity
    have h := hl b
    split_ifs <;> omega
  simp_rw [he]
  rw [Fin.sum_univ_castSucc (fun b : Fin (n+1) ↦ W - if b=Fin.last n then 1 else 0)]
  simp_rw [ite_eq_right (pathBond_castSucc_ne_last _),Nat.sub_zero]
  simp only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  rw [Nat.mul_comm n W,Nat.mul_succ]
  omega

/-- Each full table has the stated reference probability times the
normalized marked occupancy product and its endpoint factor. -/
theorem kernelFullTableWeight_eq_reference (hW : 2 ≤ W) (a d : Fin W) (q : ℝ)
    (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (hs : ∀ b j, ¬OpenAdjacent b j → B b j=0) :
    let A := kernelFullRowCapacity W l
    let T := kernelTransverseCapacity W l
    (∏ b, ((kernelForcedCapacity a d b).choose (l b) : ℝ)) * (3 * (W : ℝ) * q)^(∑ b, l b) *
      tableFactorialWeight A T B * pathMarkedCellProduct κ B =
      kernelReferenceConstant W n q * kernelForcedEndpointFactor a d l *
        kernelReferenceTableProduct ((W : ℝ)*q) l A B * kernelNormalizedMarkProduct W κ B := by
  let A := kernelFullRowCapacity W l
  let T := kernelTransverseCapacity W l
  let t := (W : ℝ)*q
  let C : ℝ := ∏ b, ((kernelForcedCapacity a d b).choose (l b) : ℝ)
  let f : ℝ := ((W-1).factorial : ℝ)^(n+1)
  let L : ℝ := ∏ b, ((l b).factorial : ℝ)
  let R : ℝ := ∏ b, ((A b).factorial : ℝ)
  let Tfac : ℝ := ∏ b, ((T b).factorial : ℝ)
  let D : ℝ := ∏ p : Fin (n+1) × Fin (n+1), ((B p.1 p.2).factorial : ℝ)
  let E : ℝ := (Real.exp t)^(n+1) * (3 : ℝ)^(W*(n+1)-1)
  let η := kernelForcedEndpointFactor a d l
  let π := kernelReferenceTableProduct t l A B
  let M := kernelNormalizedMarkProduct W κ B
  let X := (3*t)^(∑ b, l b)
  have hF : C*Tfac = f/L*η := by
    change (∏ b, ((kernelForcedCapacity a d b).choose (l b) : ℝ)) *
      (∏ b, ((W-1-l b).factorial : ℝ)) = _
    rw [prod_kernelForced_choose_factorial hW a d l hl,Finset.prod_div_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hE : X/L*(R/D) = E*π := by
    have h := prod_kernelAllocationWeight_eq_reference t l A B hs
    simp_rw [Finset.prod_mul_distrib,Finset.prod_div_distrib] at h
    rw [Finset.prod_pow_eq_pow_sum,
      ← Fintype.prod_prod_type (fun p : Fin (n+1) × Fin (n+1) ↦ ((B p.1 p.2).factorial : ℝ)),
      sum_forced_and_fullCapacity (by omega : 0 < W) l hl] at h
    exact h
  dsimp only
  rw [pathMarkedCellProduct_eq_normalized (show 0 < W by omega) κ B]
  change C*(3*(W : ℝ)*q)^(∑ b, l b)*(R*Tfac/D)*((W : ℝ)^n*M) =
    (f*(Real.exp t)^(n+1)*(3 : ℝ)^(W*(n+1)-1)*(W : ℝ)^n)*η*π*M
  have ht : (3 : ℝ)*W*q=3*t := by unfold t; ring
  rw [ht]
  change C*X*(R*Tfac/D)*((W : ℝ)^n*M) = _
  calc
    _ = (C*Tfac)*(X*(R/D))*((W : ℝ)^n*M) := by ring
    _ = f*η*(X/L*(R/D))*((W : ℝ)^n*M) := by rw [hF]; ring
    _ = _ := by rw [hE]; unfold E; ring

end NHBandPoisson
