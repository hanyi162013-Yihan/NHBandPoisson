module

public import NHBandPoisson.GrowingDensityPinnedBranchRatioComparison
public import NHBandPoisson.GrowingDensityPinnedReferenceBranch
public import NHBandPoisson.GrowingDensityPinnedLogWindowFlatness
public import NHBandPoisson.GrowingDensityFrozenPinRatio

/-! The actual allocation sums share the reference units, so a
comparison on typical tables controls the manuscript branch ratio. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem growingDensityPinnedRawBranchRatio_eq_reference {n W : ℕ} (hW : 2≤W)
    (r : Fin (n+1)) (q : ℝ) (y : Fin n → ℝ) :
    growingDensityPinnedRawBranchSum W r false q y/growingDensityPinnedRawBranchSum W r true q y =
      growingDensityPinnedTableBranchSum W r false q y/growingDensityPinnedTableBranchSum W r true q y := by
  have h (b : Bool) : growingDensityPinnedRawBranchSum W r b q y =
      kernelReferenceConstant W n q*growingDensityPinnedTableBranchSum W r b q y := by
    rw [growingDensityPinnedRawBranchSum_eq_reference hW]
    unfold growingDensityPinnedTableBranchSum growingDensityPinnedFixedTableBranchMass
      growingDensityPinnedFixedSignTableNormalizer
    congr 1
    exact Finset.sum_comm
  rw [h false,h true,mul_div_mul_left _ _ (kernelReferenceConstant_pos (by omega) n q).ne']

theorem eventually_growingDensityPinnedRawBranchRatio_le_of_typical
    (δ D M C : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) (hD : 0≤D) (hM : 0≤M) (hC : 0≤C) :
    ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, ((n+1:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) →
      ∀ (r : Fin (n+1)) (q : ℝ), 0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
      2*growingDensityPinnedBufferLength W≤r.val →
      r.val+2*growingDensityPinnedBufferLength W≤n →
      ∀ ε≥0, (∀ z∈growingDensityPinnedFeasibleTables W r,
        (∀ i∈growingDensityPinnedLogWindow C W r,
          growingDensityPinnedFlatRow W q (2*(W:ℝ)^(-(1:ℝ)/20)) z i) →
        |growingDensityPinnedFixedTableBranchMass W r false q y z-
          (1+growingDensityFrozenPinRatioLimit q)*growingDensityPinnedFixedTableBranchMass W r true q y z| ≤
            ε*growingDensityPinnedFixedTableBranchMass W r true q y z) →
      |growingDensityPinnedRawBranchSum W r false q y/growingDensityPinnedRawBranchSum W r true q y -
        1-growingDensityFrozenPinRatioLimit q|≤
        (ε+|1+growingDensityFrozenPinRatioLimit q| * (W:ℝ)⁻¹)/(1-(W:ℝ)⁻¹) := by
  classical
  have hStep := eventually_growingDensityPinnedLogWindow_flat_le_all_powers δ D M C (-1)
    hδ hδ₁ hD hM hC
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hStep,eventually_ge_atTop (2:ℕ),hCast.eventually_ge_atTop (12/δ)] with W hStep hW hδW
  intro n hPath r q hq hq' y hy hLeft hRight ε hε hLocal
  let c := 1+growingDensityFrozenPinRatioLimit q
  let τ := (W:ℝ)⁻¹
  let S := growingDensityPinnedFeasibleTables W r
  let bad (z : KernelFullTable n) := ∃ i∈growingDensityPinnedLogWindow C W r,
    ¬growingDensityPinnedFlatRow W q (2*(W:ℝ)^(-(1:ℝ)/20)) z i
  let G := S.filter (fun z ↦ ¬bad z)
  have hG : G⊆S := Finset.filter_subset _ _
  have hW' : (1:ℝ)<W := by exact_mod_cast (show 1<W by omega)
  have hτ : τ<1 := by
    unfold τ
    rw [inv_eq_one_div]
    exact (div_lt_one (zero_lt_one.trans hW')).mpr hW'
  have hδW' : 12≤δ*(W:ℝ) := by simpa only [mul_comm δ (W:ℝ)] using (div_le_iff₀ hδ).mp hδW
  have hFilter : S\G=S.filter bad := by
    ext z
    by_cases hz : z∈S <;> by_cases hb : bad z <;> simp [G,hz,hb]
  have hTail (b : Bool) (κ : OpenPathEdgeAssignment n) :
      (∑ z∈S\G,growingDensityPinnedFixedSignTableProbability W r b κ q y z)≤τ := by
    rw [hFilter,Finset.sum_filter]
    have h := hStep n hPath r b κ q hq hq' y hy hLeft hRight
    rw [Real.rpow_neg_one] at h
    exact h
  have hLocal' (z : KernelFullTable n) (hz : z∈G) :
      |growingDensityPinnedFixedTableBranchMass W r false q y z-
        c*growingDensityPinnedFixedTableBranchMass W r true q y z|≤
          ε*growingDensityPinnedFixedTableBranchMass W r true q y z := by
    obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
    apply hLocal z hz
    intro i hi
    by_contra h
    exact hb ⟨i,hi,h⟩
  have h := abs_growingDensityPinnedTableBranchRatio_sub_le_commonTypical hW r q δ D hq hδ
    hq' hδW' hD y hy G hG c ε τ hε hτ hTail hLocal'
  rw [growingDensityPinnedRawBranchRatio_eq_reference hW]
  rw [show growingDensityPinnedTableBranchSum W r false q y/growingDensityPinnedTableBranchSum W r true q y-
    1-growingDensityFrozenPinRatioLimit q=
    growingDensityPinnedTableBranchSum W r false q y/growingDensityPinnedTableBranchSum W r true q y-c by
      unfold c
      ring]
  exact h

end NHBandPoisson
