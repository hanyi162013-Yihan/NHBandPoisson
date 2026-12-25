module

public import NHBandPoisson.KernelFixedTableWeights
public import NHBandPoisson.KernelReferenceBadRow

/-! Embed the balanced supported tables in the finite product reference
space and bound the bad-count exponential moment. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def kernelReferenceRowsOfTable (x : KernelFullTable n) (b : Fin (n+1)) : KernelReferenceRowState :=
  ⟨x.1 b,pathNominalRow x.2 b⟩

def kernelReferenceTableProductStates (W n : ℕ) : Finset (Fin (n+1) → KernelReferenceRowState) :=
  Fintype.piFinset (fun b ↦ kernelReferenceRowStates W (decide (b=Fin.last n)))

noncomputable def kernelReferenceBadFlag (W : ℕ) (q ε : ℝ) (b : Fin (n+1)) (r : KernelReferenceRowState) : Bool :=
  if b=0 ∨ b=Fin.last n then false else decide (kernelReferenceRowBad W q ε r)

noncomputable def kernelReferenceTableBadCount (W : ℕ) (q ε : ℝ) (x : KernelFullTable n) : ℝ :=
  ∑ b, if kernelReferenceBadFlag W q ε b (kernelReferenceRowsOfTable x b) then 1 else 0

theorem kernelReferenceRowsOfTable_mem (hW : 0 < W) (x : KernelFullTable n) (hx : x∈kernelFeasibleTables W n) :
    kernelReferenceRowsOfTable x ∈ kernelReferenceTableProductStates W n := by
  obtain ⟨hl,hB⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hR,_,hS⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp hB
  apply Fintype.mem_piFinset.mpr
  intro b
  apply Finset.mem_sigma.mpr
  constructor
  · have ha := (mem_kernelAllForcedProfiles hW x.1).mp hl b
    apply Finset.mem_range.mpr
    change x.1 b < W
    omega
  · apply (mem_kernelNominalRows _ _).mpr
    change (∑ j, pathNominalRow x.2 b j) = W-(if decide (b=Fin.last n) then 1 else 0)-x.1 b
    rw [sum_pathNominalRow x.2 b (hS b),hR b]
    unfold kernelFullRowCapacity
    by_cases hb : b=Fin.last n <;> simp [hb]

theorem pathNominalRow_apply_of_supported {B : Fin (n+1) → Fin (n+1) → ℕ}
    {b j : Fin (n+1)} (hj : OpenAdjacent b j) :
    pathNominalRow B b ((pathNominalColumnEquiv b).symm ⟨j,hj⟩).val = B b j := by
  let e := pathNominalColumnEquiv b
  let i := e.symm ⟨j,hj⟩
  have h : pathNominalColumn b i.val=j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)
  change pathNominalRow B b i.val = B b j
  rw [pathNominalRow,ite_eq_left i.property,h]

theorem kernelReferenceRowsOfTable_injOn (W n : ℕ) :
    Set.InjOn (kernelReferenceRowsOfTable (n := n)) ↑(kernelFeasibleTables W n) := by
  intro x hx y hy h
  have he (b : Fin (n+1)) : kernelReferenceRowsOfTable x b = kernelReferenceRowsOfTable y b := congrFun h b
  have h1 : x.1=y.1 := funext fun b ↦ congrArg Sigma.fst (he b)
  have hR (b : Fin (n+1)) : pathNominalRow x.2 b = pathNominalRow y.2 b := congrArg (fun r : KernelReferenceRowState ↦ r.2) (he b)
  have hSx := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hx).2 |>.2.2
  have hSy := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hy).2 |>.2.2
  have h2 : x.2=y.2 := by
    funext b j
    by_cases h : OpenAdjacent b j
    · rw [← pathNominalRow_apply_of_supported (B := x.2) h,← pathNominalRow_apply_of_supported (B := y.2) h,hR b]
    · rw [hSx b j h,hSy b j h]
  exact Sigma.ext h1 (heq_of_eq h2)

theorem kernelFeasibleTableReferenceWeight_eq_rows (W : ℕ) (q : ℝ) (x : KernelFullTable n) :
    kernelFeasibleTableReferenceWeight W q x =
      ∏ b, kernelReferenceRowWeight W (decide (b=Fin.last n)) q (kernelReferenceRowsOfTable x b) := by
  unfold kernelFeasibleTableReferenceWeight kernelReferenceTableProduct
  apply Finset.prod_congr rfl
  intro b _
  unfold kernelReferenceRowWeight kernelReferenceRowsOfTable kernelFullRowCapacity
  by_cases hb : b=Fin.last n <;> simp [hb]

/-- The bad-count exponential moment on feasible tables is dominated by
that on the independent subprobability product of reference rows. -/
theorem kernelReferenceTable_badMoment_le (hW : 0 < W) (q ε s : ℝ) (hq : 0 ≤ q) (hq' : q≤1)
    (hε : 0 ≤ ε) (hε' : ε≤2)
    (hRate : 8*Real.exp (-(W : ℝ)*ε^2/16) ≤ Real.exp (-s)) :
    (∑ x ∈ kernelFeasibleTables W n, kernelFeasibleTableReferenceWeight W q x *
      Real.exp (s*kernelReferenceTableBadCount W q ε x)) ≤ (2 : ℝ)^(n+1) := by
  let S (b : Fin (n+1)) := kernelReferenceRowStates W (decide (b=Fin.last n))
  let w (b : Fin (n+1)) := kernelReferenceRowWeight W (decide (b=Fin.last n)) q
  let bad := @kernelReferenceBadFlag n W q ε
  let F (x : Fin (n+1) → KernelReferenceRowState) :=
    (∏ b, w b (x b)) * Real.exp (s*∑ b, if bad b (x b) then (1 : ℝ) else 0)
  have hBad (b : Fin (n+1)) : (∑ x ∈ S b, if bad b x then w b x else 0) ≤ Real.exp (-s) := by
    by_cases hb : b=0 ∨ b=Fin.last n
    · simp [bad,kernelReferenceBadFlag,hb, (Real.exp_pos (-s)).le]
    · have hlast : b≠Fin.last n := fun h ↦ hb (Or.inr h)
      simp only [S,w,bad,kernelReferenceBadFlag,ite_eq_right hb]
      simp only [hlast,decide_false,decide_eq_true_eq]
      exact (sum_kernelReferenceRowBad_le W q ε hq hq' hε hε').trans hRate
  have hind := kernelIndependentBadCount_expMoment_le_finsets S w bad s
    (fun b x _ ↦ kernelReferenceRowWeight_nonneg W (decide (b=Fin.last n)) q hq x)
    (fun b ↦ sum_kernelReferenceRowWeight_le_one W (decide (b=Fin.last n)) q hq) hBad
  have hf (x : Fin (n+1) → KernelReferenceRowState) : 0 ≤ F x := by
    exact mul_nonneg (Finset.prod_nonneg fun b _ ↦ kernelReferenceRowWeight_nonneg W _ q hq (x b)) (Real.exp_pos _).le
  calc
    _ = ∑ x ∈ kernelFeasibleTables W n, F (kernelReferenceRowsOfTable x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [kernelFeasibleTableReferenceWeight_eq_rows]
      rfl
    _ = ∑ x ∈ (kernelFeasibleTables W n).image kernelReferenceRowsOfTable, F x := by
      rw [Finset.sum_image (kernelReferenceRowsOfTable_injOn W n)]
    _ ≤ ∑ x ∈ kernelReferenceTableProductStates W n, F x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ ↦ hf x)
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact kernelReferenceRowsOfTable_mem hW x hx
    _ ≤ _ := by
      change (∑ x ∈ Fintype.piFinset S, (∏ i, w i (x i)) *
        Real.exp (s*∑ i, if bad i (x i) then (1 : ℝ) else 0)) ≤ _
      exact hind.trans_eq (congrArg ((2 : ℝ)^·) (Fintype.card_fin (n+1)))

end NHBandPoisson
