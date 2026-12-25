module

public import NHBandPoisson.KernelBalancedWitnessRows
public import NHBandPoisson.KernelFixedTableWeights
public import Mathlib.Algebra.Order.Floor.Semiring

/-! A compatible witness with forced counts at the Poisson mode and
uniform off-diagonal occupation in both directions. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def kernelBalancedLevel (W : ℕ) (q : ℝ) : ℕ := Nat.floor ((W : ℝ)*q)

noncomputable def kernelBalancedWitness (W n : ℕ) (q : ℝ) : KernelFullTable n :=
  ⟨fun _ ↦ kernelBalancedLevel W q, kernelSymmetricAllocation (W-kernelBalancedLevel W q)⟩

def kernelBalancedOrientation (n : ℕ) : OpenPathEdgeAssignment n := ⟨Fin.succ,fun _ ↦ .inr rfl⟩

theorem kernelBalancedLevel_le (hW : 0 < W) {q : ℝ} (hq : 0 ≤ q) (hq' : q<1) :
    kernelBalancedLevel W q ≤ W-1 := by
  have h : (kernelBalancedLevel W q : ℝ) ≤ (W : ℝ)*q := Nat.floor_le (by positivity)
  have hW' : (0 : ℝ)<W := by exact_mod_cast hW
  have h' : (kernelBalancedLevel W q : ℝ)<(W : ℝ) := h.trans_lt (by nlinarith only [mul_lt_mul_of_pos_left hq' hW'])
  have hNat : kernelBalancedLevel W q<W := by exact_mod_cast h'
  omega

theorem kernelBalancedUnforced_ge (hW : 0 < W) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q≤1-δ) :
    δ*(W : ℝ) ≤ ((W-kernelBalancedLevel W q : ℕ) : ℝ) := by
  have hL := kernelBalancedLevel_le hW hq (by linarith : q<1)
  have h : (kernelBalancedLevel W q : ℝ) ≤ (W : ℝ)*q := Nat.floor_le (by positivity)
  rw [Nat.cast_sub (hL.trans (Nat.sub_le _ _))]
  have hQ := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg W : 0 ≤ (W : ℝ))
  nlinarith only [h,hQ]

theorem kernelBalancedWitness_capacity (W : ℕ) (q : ℝ) (b : Fin (n+1)) :
    kernelFullRowCapacity W (kernelBalancedWitness W n q).1 b = kernelAllocationCapacity (W-kernelBalancedLevel W q) b := by
  unfold kernelFullRowCapacity kernelAllocationCapacity kernelBalancedWitness
  dsimp only
  omega

theorem kernelBalancedWitness_feasible (hW : 0 < W) (q : ℝ) (hq : 0 ≤ q) (hq' : q<1)
    (hA : 3 ≤ W-kernelBalancedLevel W q) : kernelBalancedWitness W n q ∈ kernelFeasibleTables W n := by
  let x := kernelBalancedWitness W n q
  let A := W-kernelBalancedLevel W q
  apply Finset.mem_sigma.mpr
  constructor
  · apply (mem_kernelAllForcedProfiles hW x.1).mpr
    intro b
    exact kernelBalancedLevel_le hW hq hq'
  · apply (mem_canonicalSupportedTables _ _ OpenAdjacent _).mpr
    constructor
    · intro b
      rw [kernelBalancedWitness_capacity W q b]
      exact kernelSymmetricAllocation_rowMargin hA b
    constructor
    · intro b
      rw [kernelBalancedWitness_capacity W q b]
      exact kernelSymmetricAllocation_columnMargin hA b
    · intro b j h
      exact kernelSymmetricAllocation_openSupport A b j h

theorem kernelBalancedWitness_containsMarks (W : ℕ) (q : ℝ) (hA : 3 ≤ W-kernelBalancedLevel W q) :
    ∀ i j : Fin (n+1), pathMarkedCells (kernelBalancedOrientation n) i j ≤ (kernelBalancedWitness W n q).2 i j := by
  intro i j
  refine Fin.lastCases ?_ (fun e ↦ ?_) j
  · simp [pathMarkedCells_at_last]
  · rw [pathMarkedCells_at_castSucc]
    change (if e.succ=i then (1 : ℕ) else 0) ≤ kernelSymmetricAllocation (W-kernelBalancedLevel W q) i e.castSucc
    by_cases h : e.succ=i
    · subst i
      rw [ite_eq_left rfl,kernelSymmetricAllocation_edge]
      omega
    · simp [h]

theorem kernelBalancedWitness_marks_lower (hW : 0 < W) (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 < δ)
    (hq' : q≤1-δ) (hLarge : 6 ≤ δ*(W : ℝ)) :
    (δ/6)^n ≤ kernelNormalizedMarkProduct W (kernelBalancedOrientation n) (kernelBalancedWitness W n q).2 := by
  let A := W - kernelBalancedLevel W q
  have hA : δ*(W : ℝ) ≤ (A : ℝ) := kernelBalancedUnforced_ge hW hq hδ hq'
  have hA6 : (6 : ℝ) ≤ A := hLarge.trans hA
  have hDiv : (A : ℝ) ≤ 3*((A/3 : ℕ) : ℝ)+2 := by exact_mod_cast (show A ≤ 3*(A/3)+2 by omega)
  calc
    _ = ∏ _e : Fin n, δ/6 := by simp [div_pow]
    _ ≤ _ := by
      unfold kernelNormalizedMarkProduct
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro e _
      change δ/6 ≤ (kernelSymmetricAllocation A e.succ e.castSucc : ℝ) / (W : ℝ)
      rw [kernelSymmetricAllocation_edge]
      apply (le_div_iff₀ (show (0 : ℝ)<W by exact_mod_cast hW)).mpr
      nlinarith only [hA,hA6,hDiv]

end NHBandPoisson
