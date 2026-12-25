module

public import NHBandPoisson.GrowingDensityPinnedTableScoreWidthRate

/-! Atypical tables contribute only their mass times the global
log-slope bound. The good-table score uses its own relative estimate. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_growingDensityPinnedBranchLogScore_le_of_typical {n W : ℕ} (hW : 2≤W)
    (r : Fin (n+1)) (b : Bool) (q δ D : ℝ) (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ)
    (hδW : 12≤δ*(W:ℝ)) (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e,|y e|≤D) (e : Fin n)
    (G : Finset (KernelFullTable n)) (hG : G⊆growingDensityPinnedFeasibleTables W r)
    (ε τ : ℝ) (hε : 0≤ε)
    (hTail : ∀ κ : OpenPathEdgeAssignment n,
      (∑ x∈growingDensityPinnedFeasibleTables W r\G,growingDensityPinnedFixedSignTableProbability W r b κ q y x)≤τ)
    (hLocal : ∀ x∈G, |growingDensityPinnedFixedTableScoreNumerator W r b q y x e|≤
      ε*growingDensityPinnedFixedTableBranchMass W r b q y x) :
    |growingDensityPinnedBranchLogScore W r b q y e|≤ε+14*τ := by
  classical
  let S := growingDensityPinnedFeasibleTables W r
  let w (κ : OpenPathEdgeAssignment n) := growingDensityPinnedFixedSignTableWeight W r b κ q y
  let Z (κ : OpenPathEdgeAssignment n) := growingDensityPinnedFixedSignTableNormalizer W r b κ q y
  let N (x : KernelFullTable n) := growingDensityPinnedFixedTableScoreNumerator W r b q y x e
  let M := growingDensityPinnedFixedTableBranchMass W r b q y
  let H := growingDensityPinnedTableBranchSum W r b q y
  have hH : 0<H := growingDensityPinnedTableBranchSum_pos hW r b q δ D hq hδ hq' hδW hD y hy
  have hZ (κ : OpenPathEdgeAssignment n) : 0<Z κ :=
    (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
      0<growingDensityPinnedFixedSignNormalizerLower W n δ D).trans_le
      (growingDensityPinnedFixedSignTableNormalizer_lower hW r b κ q δ D hq hδ hq' hδW hD y hy)
  have hw (κ : OpenPathEdgeAssignment n) (x : KernelFullTable n) (hx : x∈S) : 0≤w κ x := by
    have h := (growingDensityPinnedFixedSignTableProbability_bounds hW r b κ q δ D hq hδ hq'
      hδW hD y hy x hx).1
    change 0≤w κ x/Z κ at h
    simpa only [zero_mul] using (le_div_iff₀ (hZ κ)).mp h
  have hM (x : KernelFullTable n) (hx : x∈S) : 0≤M x := Finset.sum_nonneg fun κ _ ↦ hw κ x hx
  have hMass : H=∑ κ,Z κ := by
    unfold H growingDensityPinnedTableBranchSum growingDensityPinnedFixedTableBranchMass Z
      growingDensityPinnedFixedSignTableNormalizer
    exact Finset.sum_comm
  have hBad : (∑ x∈S\G,M x)≤τ*H := by
    unfold M growingDensityPinnedFixedTableBranchMass
    rw [hMass,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro κ _
    have h := hTail κ
    unfold growingDensityPinnedFixedSignTableProbability at h
    rw [← Finset.sum_div] at h
    exact (div_le_iff₀ (hZ κ)).mp h
  have hN (x : KernelFullTable n) (hx : x∈S) : |N x|≤14*M x := by
    unfold N M growingDensityPinnedFixedTableScoreNumerator growingDensityPinnedFixedTableBranchMass
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro κ _
    rw [abs_mul,abs_of_nonneg (hw κ x hx),mul_comm 14]
    exact mul_le_mul_of_nonneg_left (abs_growingDensityPinnedFixedSignTableScore_le W r b κ q hq y x e) (hw κ x hx)
  have hGsum : (∑ x∈G,M x)≤H :=
    Finset.sum_le_sum_of_subset_of_nonneg hG fun x hx _ ↦ hM x hx
  change |(∑ x∈S,N x)/H|≤_
  rw [abs_div,abs_of_pos hH]
  apply (div_le_iff₀ hH).mpr
  calc
    _ ≤ ∑ x∈S,|N x| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ x∈S\G,|N x|)+(∑ x∈G,|N x|) := (Finset.sum_sdiff hG).symm
    _ ≤ 14*(∑ x∈S\G,M x)+ε*(∑ x∈G,M x) := by
      simp_rw [Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun x hx ↦ hN x (Finset.mem_sdiff.mp hx).1)
        (Finset.sum_le_sum hLocal)
    _ ≤ 14*(τ*H)+ε*H := add_le_add (mul_le_mul_of_nonneg_left hBad (by norm_num))
      (mul_le_mul_of_nonneg_left hGsum hε)
    _ = _ := by ring

end NHBandPoisson
