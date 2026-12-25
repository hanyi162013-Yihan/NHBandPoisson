module

public import NHBandPoisson.CrossoverDiagonalSiteMoments
public import NHBandPoisson.GinibreComplexIntervalSketch

/-! The sum of standardized coordinate powers splits exactly into the
old rank, the new diagonal, and the new conditioned shear row. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k

def crossoverFrameSitePowerSum (s : ℝ) (p : ℕ) (x : X) : ℝ :=
  (∑ j, |s * x.1 j| ^ p) +
    ∑ a : FlagLowerEntry k × Fin 2, |s * ginibreComplexVectorRealification x.2 a| ^ p

theorem crossoverFrameSitePowerSum_nonneg (s : ℝ) (p : ℕ) (x : X) :
    0 ≤ crossoverFrameSitePowerSum s p x := by
  unfold crossoverFrameSitePowerSum
  positivity

theorem measurable_crossoverFrameSitePowerSum (s : ℝ) (p : ℕ) :
    Measurable (crossoverFrameSitePowerSum (k := k) s p) := by
  unfold crossoverFrameSitePowerSum
  apply Measurable.add
  · fun_prop
  · refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
    have h : Measurable (fun x : X ↦ ginibreComplexVectorRealification x.2 a) := by
      change Measurable (fun x : X ↦ if a.2 = 0 then (x.2 a.1).re else (x.2 a.1).im)
      by_cases hZero : a.2 = 0 <;> simp only [hZero, ite_true, ite_false] <;> fun_prop
    exact (continuous_abs.measurable.comp (h.const_mul s)).pow_const p

private theorem two_mul_ginibreFrameClosingRowLogDiagonal (a : Fin n → ℝ) (i : Fin (n + 1)) :
    2 * ginibreFrameClosingRowLogDiagonal a i = crossoverScalarFullIncrements a i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [ginibreFrameClosingRowLogDiagonal, crossoverScalarFullIncrements, Fin.snoc_last]
    rw [← Finset.sum_div]
    ring
  · simp only [ginibreFrameClosingRowLogDiagonal, crossoverScalarFullIncrements, Fin.snoc_castSucc]
    ring

theorem hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble
    (x : Fin n → X) (a : Fin n → ℝ) (w : Fin n → Fin k → ℂ) (i : Fin (n + 1)) :
    hermitianLastCoordinateSplitEquiv k
        (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w) i) =
      (crossoverScalarFullIncrements a i,
        ((fun b ↦ ginibreFrameClosedShearRow a x w (i,b)), ginibreFrameCloseCoordinates x i)) := by
  obtain ⟨z, hz⟩ := surjective_ginibreFrameClosingUpperRowShift a x w
  subst w
  have hC : ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a
      (ginibreFrameClosingUpperRowShift a x z)) i = ginibreFrameExtendClosedRow a x z i :=
    (congrFun (ginibreFrameExtendClosedRow_eq_close a x z) i).symm
  have hSplit := congrArg (hermitianLastCoordinateSplitEquiv k) hC
  unfold ginibreFrameExtendClosedRow at hSplit
  rw [(hermitianLastCoordinateSplitEquiv k).apply_symm_apply,
    two_mul_ginibreFrameClosingRowLogDiagonal] at hSplit
  rw [hSplit]
  congr 1
  apply Prod.ext
  · funext b
    exact (congrArg (fun v : ℝ × ((Fin k → ℂ) × X) ↦ v.2.1 b) hSplit).symm
  · rfl

theorem crossoverFrameSitePowerSum_split (s : ℝ) (p : ℕ)
    (x : HermitianMatrixCoordinates (k + 1)) :
    let y := hermitianLastCoordinateSplitEquiv k x
    crossoverFrameSitePowerSum s p x =
      |s * y.1| ^ p + (∑ a : Fin k × Fin 2, |s * ginibreComplexVectorRealification y.2.1 a| ^ p) +
        crossoverFrameSitePowerSum s p y.2.2 := by
  simp only [hermitianLastCoordinateSplitEquiv_apply, crossoverFrameSitePowerSum]
  rw [Fin.sum_univ_castSucc, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (hermitianLastUpperEntrySplit k)
    (fun b ↦ ∑ c : Fin 2, |s * ginibreComplexVectorRealification x.2 (b,c)| ^ p),
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hermitianLastUpperEntrySplit, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr,
    ginibreComplexVectorRealification, WithLp.ofLp_toLp]
  abel

theorem crossoverFrameSitePowerSum_close_assemble (s : ℝ) (p : ℕ)
    (x : Fin n → X) (a : Fin n → ℝ) (w : Fin n → Fin k → ℂ) (i : Fin (n + 1)) :
    crossoverFrameSitePowerSum s p (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w) i) =
      |s * crossoverScalarFullIncrements a i| ^ p +
        (∑ b : Fin k × Fin 2, |s * ginibreFrameFullConditionedRowSiteReadout a x w (i,b)| ^ p) +
        crossoverFrameSitePowerSum s p (ginibreFrameCloseCoordinates x i) := by
  have he := crossoverFrameSitePowerSum_split s p
    (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w) i)
  dsimp only at he
  rw [hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble] at he
  rw [he, ginibreFrameFullConditionedRowSiteReadout_closedShearRow]
  rfl

end NHBandPoisson
