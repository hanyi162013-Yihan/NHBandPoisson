module

public import PeriodicBands.ComplexProjectionGeometry

/-! # A rectangular Euclidean operator bounded by its actual entry energy -/

@[expose] public section
noncomputable section
open Matrix LinearMap
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

theorem rectangular_l2_operator_le_sqrt_energy {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (A : Matrix κ ι ℂ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ :=
    ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := κ) (n := ι)).trans (LinearMap.toContinuousLinearMap (𝕜 := ℂ)
      (E := EuclideanSpace ℂ ι) (F' := EuclideanSpace ℂ κ))) A
  have hcols : (∑ j, ‖T (WithLp.toLp 2 (Pi.single j 1))‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change ‖WithLp.toLp 2 (A *ᵥ Pi.single j 1)‖ ^ 2 = _
    rw [Matrix.mulVec_single_one, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.col_apply]
  change ‖T‖ ≤ _
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have hx : x = ∑ j, (x j) • WithLp.toLp 2 (Pi.single j 1) := by
    ext i
    simp [Pi.single_apply]
  calc
    ‖T x‖ = ‖T (∑ j, (x j) • WithLp.toLp 2 (Pi.single j 1))‖ := congrArg norm (congrArg T hx)
    _ = ‖∑ j, (x j) • T (WithLp.toLp 2 (Pi.single j 1))‖ := by
      rw [map_sum]
      simp_rw [map_smul]
    _ ≤ ∑ j, ‖x j‖ * ‖T (WithLp.toLp 2 (Pi.single j 1))‖ := by
      simpa only [norm_smul] using norm_sum_le Finset.univ
        (fun j => (x j) • T (WithLp.toLp 2 (Pi.single j 1)))
    _ ≤ Real.sqrt (∑ j, ‖x j‖ ^ 2) * Real.sqrt (∑ j, ‖T (WithLp.toLp 2 (Pi.single j 1))‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = _ := by
      rw [hcols, ← EuclideanSpace.norm_sq_eq x, Real.sqrt_sq (norm_nonneg x), mul_comm]

theorem rectangular_l2_operator_unit_entry_bound {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hrk : r ≤ k) : ‖A‖ ≤ k := by
  apply (rectangular_l2_operator_le_sqrt_energy A).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hSum : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ (r : ℝ) * k := by
    calc
      _ ≤ ∑ _i : Fin r, ∑ _j : Fin k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
      _ = _ := by simp
  have hDim : (r : ℝ) ≤ k := by exact_mod_cast hrk
  nlinarith

end PeriodicBands
