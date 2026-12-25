module

public import NHBandPoisson.GrowingDensityPinnedTableTypical

/-! Independent reference rows give a product penalty if every row in a
window is atypical, even with arbitrary exterior rows. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

private theorem growingDensityPinnedWindowRow_mem (hW : 0<W) (r : Fin (n+1))
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r) (i : Fin (n+1)) :
    kernelReferenceRowsOfTable x i∈kernelReferenceRowStates W (decide (i=r)) := by
  obtain ⟨hL,hB⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hRows,_,hS⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp hB
  apply Finset.mem_sigma.mpr
  constructor
  · apply Finset.mem_range.mpr
    have := (mem_kernelAllForcedProfiles hW x.1).mp hL i
    change x.1 i<W
    omega
  · apply (mem_kernelNominalRows _ _).mpr
    change (∑ j,pathNominalRow x.2 i j)=W-(if decide (i=r) then 1 else 0)-x.1 i
    rw [sum_pathNominalRow x.2 i (hS i),hRows i]
    by_cases hi : i=r <;> simp [growingDensityPinnedTableCapacity,hi]

private theorem growingDensityPinnedWindowRows_injOn (W : ℕ) (r : Fin (n+1))
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) :
    Set.InjOn (fun z (i : ↥R) ↦ kernelReferenceRowsOfTable z i.val) ↑(growingDensityPinnedExteriorFiber W r R x) := by
  intro y hy z hz h
  obtain ⟨hY,hYExt⟩ := (mem_growingDensityPinnedExteriorFiber W r R x y).mp hy
  obtain ⟨hZ,hZExt⟩ := (mem_growingDensityPinnedExteriorFiber W r R x z).mp hz
  have hSuppY := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hY).2 |>.2.2
  have hSuppZ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hZ).2 |>.2.2
  have hL (i : Fin (n+1)) : y.1 i=z.1 i := by
    by_cases hi : i∈R
    · exact congrArg Sigma.fst (congrFun h ⟨i,hi⟩)
    · exact (hYExt i hi).1.trans (hZExt i hi).1.symm
  have hB (i j : Fin (n+1)) : y.2 i j=z.2 i j := by
    by_cases hi : i∈R
    · by_cases hij : OpenAdjacent i j
      · have hN := congrArg (fun t : KernelReferenceRowState ↦ t.2) (congrFun h ⟨i,hi⟩)
        change pathNominalRow y.2 i=pathNominalRow z.2 i at hN
        rw [← pathNominalRow_apply_of_supported (B:=y.2) hij,
          ← pathNominalRow_apply_of_supported (B:=z.2) hij,hN]
      · rw [hSuppY i j hij,hSuppZ i j hij]
    · exact ((hYExt i hi).2 j).trans ((hZExt i hi).2 j).symm
  exact Sigma.ext (funext hL) (heq_of_eq (funext fun i ↦ funext (hB i)))

private theorem growingDensityPinnedWindowReferenceProduct_eq_rows (W : ℕ) (r : Fin (n+1))
    (q : ℝ) (R : Finset (Fin (n+1))) (x : KernelFullTable n) :
    growingDensityPinnedWindowReferenceProduct W r q R x =
      ∏ i : ↥R,kernelReferenceRowWeight W (decide (i.val=r)) q (kernelReferenceRowsOfTable x i.val) := by
  unfold growingDensityPinnedWindowReferenceProduct
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i.val=r <;>
    simp [kernelReferenceRowWeight,kernelReferenceRowsOfTable,growingDensityPinnedTableCapacity,h]

theorem probeBuffer_reference_allBad (hW : 0<W) (r : Fin (n+1))
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) :
    (∑ z∈growingDensityPinnedExteriorFiber W r R x,
      if ∀ i : ↥R,kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i.val)
      then growingDensityPinnedWindowReferenceProduct W r q R z else 0) ≤
        (8*Real.exp (-(W:ℝ)*ε^2/16))^R.card := by
  classical
  let S := growingDensityPinnedExteriorFiber W r R x
  let data (z : KernelFullTable n) (j : ↥R) := kernelReferenceRowsOfTable z j.val
  let bad := kernelReferenceRowBad W q ε
  let Z := S.filter (fun z ↦ ∀ i,bad (data z i))
  let w (j : ↥R) := kernelReferenceRowWeight W (decide (j.val=r)) q
  let C (j : ↥R) := kernelReferenceRowStates W (decide (j.val=r))
  let V (j : ↥R) := (C j).filter bad
  let G (u : ↥R → KernelReferenceRowState) := ∏ j,w j (u j)
  let p := 8*Real.exp (-(W:ℝ)*ε^2/16)
  have hSubset : Z.image data⊆Fintype.piFinset V := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hz,hbad⟩ := Finset.mem_filter.mp hz
    have hzFeas := (mem_growingDensityPinnedExteriorFiber W r R x z).mp hz |>.1
    apply Fintype.mem_piFinset.mpr
    intro j
    have hj := growingDensityPinnedWindowRow_mem hW r z hzFeas j.val
    exact Finset.mem_filter.mpr ⟨hj,hbad j⟩
  have hRow (j : ↥R) : (∑ u∈V j,w j u) ≤ p := by
    simpa only [V,Finset.sum_filter,C,w,bad,p] using
      sum_growingDensityPinnedReferenceRowBad_le W (decide (j.val=r)) q ε hq hq' hε hε' hεW
  calc
    _ = ∑ z∈Z,G (data z) := by
      simp only [Z,S,Finset.sum_filter,growingDensityPinnedWindowReferenceProduct_eq_rows,G,data,w,bad]
    _ = ∑ u∈Z.image data,G u := by
      rw [Finset.sum_image ((growingDensityPinnedWindowRows_injOn W r R x).mono
        (show (↑Z : Set (KernelFullTable n))⊆↑S from Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    _ ≤ ∑ u∈Fintype.piFinset V,G u := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun u _ _ ↦
        Finset.prod_nonneg fun j _ ↦ kernelReferenceRowWeight_nonneg W (decide (j.val=r)) q hq (u j))
    _ = ∏ j,∑ u∈V j,w j u := (Finset.prod_univ_sum V w).symm
    _ ≤ ∏ _j : ↥R,p := Finset.prod_le_prod₀
      (fun j _ ↦ Finset.sum_nonneg fun u _ ↦ kernelReferenceRowWeight_nonneg W (decide (j.val=r)) q hq u)
      (fun j _ ↦ hRow j)
    _ = _ := by simp [p]


end NHBandPoisson

