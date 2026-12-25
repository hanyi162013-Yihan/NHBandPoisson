module

public import NHBandPoisson.OpenKernelBlockCardinality
public import NHBandPoisson.KernelAllocationWeight

/-! The two terminal forced-label factors in (D.2). -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def kernelForcedCapacity (a d : Fin W) (b : Fin (n+1)) : ℕ :=
  W - if b=Fin.last n ∧ a≠d then 2 else 1

noncomputable def kernelForcedEndpointFactor (a d : Fin W) (l : Fin (n+1) → ℕ) : ℝ :=
  if a=d then 1 else (((W-1-l (Fin.last n) : ℕ) : ℝ) / ((W-1 : ℕ) : ℝ))

theorem kernelForcedCapacity_le (a d : Fin W) (b : Fin (n+1)) :
    kernelForcedCapacity a d b ≤ W-1 := by
  unfold kernelForcedCapacity
  split <;> omega

/-- Multiplying by the transverse column factorials leaves the same
factor in every regular block and the branch-specific terminal weight. -/
theorem prod_kernelForced_choose_factorial (hW : 2 ≤ W) (a d : Fin W) (l : Fin (n+1) → ℕ)
    (hl : ∀ b, l b ≤ W-1) :
    (∏ b, ((kernelForcedCapacity a d b).choose (l b) : ℝ)) *
        (∏ b, ((W-1-l b).factorial : ℝ)) =
      (∏ b, (((W-1).factorial : ℝ) / (l b).factorial)) * kernelForcedEndpointFactor a d l := by
  let P (b : Fin (n+1)) := ((kernelForcedCapacity a d b).choose (l b) : ℝ) * ((W-1-l b).factorial : ℝ)
  let Q (b : Fin (n+1)) := (((W-1).factorial : ℝ) / (l b).factorial)
  rw [← Finset.prod_mul_distrib]
  change (∏ b, P b) = (∏ b, Q b) * _
  rw [Fin.prod_univ_castSucc P,Fin.prod_univ_castSucc Q]
  have hregular : (∏ e : Fin n, P e.castSucc) = ∏ e : Fin n, Q e.castSucc := by
    apply Finset.prod_congr rfl
    intro e _
    dsimp only [P,Q]
    have hcap : kernelForcedCapacity a d e.castSucc=W-1 := by
      simp [kernelForcedCapacity,pathBond_castSucc_ne_last e]
    rw [hcap,choose_mul_remaining_factorial (W-1) (l e.castSucc) (hl e.castSucc)]
  rw [hregular,mul_assoc]
  congr 1
  by_cases h : a=d
  · subst d
    simpa [P,Q,kernelForcedCapacity,kernelForcedEndpointFactor] using
      choose_mul_remaining_factorial (W-1) (l (Fin.last n)) (hl (Fin.last n))
  · have hcap : kernelForcedCapacity a d (Fin.last n) = W-1-1 := by
      simp [kernelForcedCapacity,h]
      omega
    simp only [P,Q,hcap,kernelForcedEndpointFactor,ite_eq_right h]
    exact choose_omitted_mul_remaining_factorial (W-1) _ (by omega) (hl (Fin.last n))

end NHBandPoisson
