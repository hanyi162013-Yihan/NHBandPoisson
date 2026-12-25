module

public import NHBandPoisson.KernelLocalEnvelope
public import NHBandPoisson.OpenKernelReferencePositivity

/-! Per-table weight bounds on a bounded increment profile. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def openPathEdgeAssignmentBoolEquiv (n : ℕ) : (Fin n → Bool) ≃ OpenPathEdgeAssignment n where
  toFun f := ⟨fun e ↦ if f e then e.castSucc else e.succ,fun e ↦ by
    change PathIncident (if f e then e.castSucc else e.succ) e
    cases h : f e
    · exact Or.inr rfl
    · exact Or.inl rfl⟩
  invFun κ e := decide (κ.val e=e.castSucc)
  left_inv f := by
    funext e
    cases h : f e <;> simp [h,(pathBond_castSucc_ne_succ e).symm]
  right_inv κ := by
    apply Subtype.ext
    funext e
    rcases κ.property e with h | h <;> simp [h,(pathBond_castSucc_ne_succ e).symm]

theorem card_openPathEdgeAssignment (n : ℕ) : Fintype.card (OpenPathEdgeAssignment n)=2^n := by
  rw [← Fintype.card_congr (openPathEdgeAssignmentBoolEquiv n),Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem kernelReferenceBeta_le (a d : Fin W) (A : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    kernelReferenceBeta a d A b ≤ 3*(W : ℝ) := by
  unfold kernelReferenceBeta
  split
  · positivity
  · by_cases h : A b=0
    · simp [h]
    · have hl : (1 : ℝ) ≤ A b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact div_le_self (by positivity) hl

theorem kernelForcedEndpointFactor_le_one (hW : 2 ≤ W) (a d : Fin W) (l : Fin (n+1) → ℕ) :
    kernelForcedEndpointFactor a d l ≤ 1 := by
  unfold kernelForcedEndpointFactor
  split
  · exact le_rfl
  · have hw : (0 : ℝ) < ((W-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < W-1 by omega)
    apply (div_le_iff₀ hw).mpr
    rw [one_mul]
    exact_mod_cast Nat.sub_le (W-1) (l (Fin.last n))

theorem kernelReferenceLocalProduct_envelope (a d : Fin W) (z : ℂ) (hz : ‖z‖^2≤1) (A : Fin (n+1) → ℕ)
    (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n) (D : ℝ) (hD : 0 ≤ D) (hy : ∀ i, |y i|≤D) :
    (Real.exp (-3*D)/3)^(n+1) ≤ kernelReferenceLocalProduct a d z A y κ ∧
      kernelReferenceLocalProduct a d z A y κ ≤ (Real.exp (2*D)*(1+3*(W : ℝ)))^(n+1) := by
  let L := Real.exp (-3*D)/3
  let U := Real.exp (2*D)*(1+3*(W : ℝ))
  have h (b : Fin (n+1)) := maskedReferenceLocalMinor_envelope (openPathSlots b) (kernelOrientationSlots κ b)
    (one_mem_openPathSlots b) (center_notMem_kernelOrientationSlots κ b) D
    (openPathIncidentLog Fin.succ y b) (openPathIncidentLog Fin.castSucc y b) (kernelReferenceBeta a d A b) (‖z‖^2)
    hD (abs_openPathIncidentLog_le _ (Fin.succ_injective n) y D hD hy b)
    (abs_openPathIncidentLog_le _ (Fin.castSucc_injective n) y D hD hy b)
    (kernelReferenceBeta_nonneg a d A b) (sq_nonneg _) hz
  change L^(n+1) ≤ _ ∧ _ ≤ U^(n+1)
  unfold kernelReferenceLocalProduct
  constructor
  · calc
      _ = ∏ _b : Fin (n+1), L := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by unfold L; positivity) (fun b _ ↦ (h b).1)
  · calc
      _ ≤ ∏ _b : Fin (n+1), U := by
        apply Finset.prod_le_prod₀ (fun b _ ↦ (by unfold L; positivity : 0 ≤ L).trans (h b).1)
        intro b _
        exact (h b).2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (kernelReferenceBeta_le a d A b))
          (Real.exp_pos _).le)
      _ = _ := by simp

theorem kernelNormalizedMarkProduct_le_one (hW : 0 < W) (l : Fin (n+1) → ℕ) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ)
    (hB : B ∈ canonicalSupportedTables (kernelFullRowCapacity W l) (kernelFullRowCapacity W l) OpenAdjacent) :
    kernelNormalizedMarkProduct W κ B ≤ 1 := by
  have hRows := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp hB |>.1
  unfold kernelNormalizedMarkProduct
  calc
    _ ≤ ∏ _e : Fin n, (1 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro e _
      apply (div_le_iff₀ (show (0 : ℝ)<W by exact_mod_cast hW)).mpr
      rw [one_mul]
      have h : B (κ.val e) e.castSucc ≤ kernelFullRowCapacity W l (κ.val e) := by
        rw [← hRows]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      exact_mod_cast h.trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
    _ = _ := by simp

end NHBandPoisson
