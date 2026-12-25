module

public import PeriodicBands.ComplementaryRowMinor
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # Bijection weights are the actual permanent of the selected submatrix -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def selectedVarianceMatrix (V : Matrix ι ι ℝ) (I : Finset ι) (J : Set.powersetCard ι I.card) :
    Matrix (Fin I.card) (Fin I.card) ℝ :=
  V.submatrix (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (s := I) rfl))
    (Set.powersetCard.ofFinEmbEquiv.symm J)

theorem selected_variance_permanent_eq_bijection_sum (V : Matrix ι ι ℝ)
    (I : Finset ι) (J : Set.powersetCard ι I.card) :
    (selectedVarianceMatrix V I J).permanent =
      ∑ e : I ≃ J.val, ∏ i : I, V i (e i) := by
  classical
  let eI : Fin I.card ≃ I := (Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := I) rfl)).toEquiv
  let eJ := (Set.powersetCard.orderIsoOfFin J).toEquiv
  let e := Equiv.equivCongr eI eJ
  have hPerm : (selectedVarianceMatrix V I J).permanent =
      ∑ σ : Equiv.Perm (Fin I.card), ∏ i, selectedVarianceMatrix V I J i (σ i) := by
    simpa only [Matrix.permanent, Matrix.transpose_apply] using
      (Matrix.permanent_transpose (selectedVarianceMatrix V I J)).symm
  rw [hPerm]
  apply Fintype.sum_equiv e
  intro σ
  calc
    (∏ i, selectedVarianceMatrix V I J i (σ i)) =
        ∏ i, V (eI i) ((e σ) (eI i)) := by
      apply Finset.prod_congr rfl
      intro i _
      have hApply : (e σ) (eI i) = eJ (σ i) := by simp [e, Equiv.equivCongr]
      rw [hApply]
      rfl
    _ = ∏ i : I, V i ((e σ) i) := Equiv.prod_comp eI (fun i : I => V i ((e σ) i))

end PeriodicBands
