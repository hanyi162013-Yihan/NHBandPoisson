module

public import NHBandPoisson.RingCoordinateEnergySplit
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Any entrywise limit of inverse-Hessian coordinate matrices
is positive semidefinite, including repeated coordinates. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem flatScoreCoordinate_covariance_comm
    {L : ℕ} {q : ℝ} (i j : Fin L) (v w : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ p, v.val p*flatScoreLinear q L y.val p) = y.val i)
    (hw : ∀ y : RingIncrements L, (∑ p, w.val p*flatScoreLinear q L y.val p) = y.val j) :
    v.val j = w.val i := by
  rw [← hw v,← hv w,flatScoreLinear_symmetric]

theorem posSemidef_flatScoreCoordinateCovariance {ι : Type*} [Fintype ι]
    {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1-(1/2:ℝ))
    (j : ι → Fin L) (v : ι → RingIncrements L)
    (hRep : ∀ i (y : RingIncrements L),
      (∑ p, (v i).val p*flatScoreLinear q L y.val p) = y.val (j i)) :
    Matrix.PosSemidef (fun i a ↦ (v i).val (j a) : Matrix ι ι ℝ) := by
  have hSym (i a : ι) : (v i).val (j a) = (v a).val (j i) :=
    flatScoreCoordinate_covariance_comm (j i) (j a) (v i) (v a) (hRep i) (hRep a)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i a
    exact hSym a i
  intro t
  let w : RingIncrements L := ∑ i, t i • v i
  have hw (p : Fin L) : w.val p = ∑ i, t i*(v i).val p := by
    change ringCoordinateEval p (∑ i, t i • v i) = _
    rw [map_sum]
    rfl
  have hEnergy : (∑ p, w.val p*flatScoreLinear q L w.val p) = ∑ i, t i*w.val (j i) := calc
    _ = ∑ p, ∑ i, t i*((v i).val p*flatScoreLinear q L w.val p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hw,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,hRep]
  have hN := quadraticRingEnergy_nonneg hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hBulk w.val
  change 0 ≤ (∑ i : ι, t i*(∑ a : ι, (v i).val (j a)*t a))
  calc
    0 ≤ ∑ p, w.val p*flatScoreLinear q L w.val p := by
      change 0 ≤ (∑ p, w.val p*flatScoreLinear q L w.val p)/2 at hN
      linarith only [hN]
    _ = ∑ i : ι, t i*(∑ a : ι, (v i).val (j a)*t a) := by
      rw [hEnergy]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw]
      congr 1
      exact Finset.sum_congr rfl (fun a _ ↦ by rw [hSym i a,mul_comm])

theorem posSemidef_of_tendsto_matrix_entries {ι : Type*} [Fintype ι]
    (S : ℕ → Matrix ι ι ℝ) (hS : ∀ n, (S n).PosSemidef)
    (Q : Matrix ι ι ℝ) (hQ : ∀ i j, Tendsto (fun n ↦ S n i j) atTop (𝓝 (Q i j))) :
    Q.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    have hEq (n : ℕ) : S n j i = S n i j := congrFun (congrFun (hS n).isHermitian.eq i) j
    exact tendsto_nhds_unique ((hQ j i).congr hEq) (hQ i j)
  intro t
  have hLim (i : ι) : Tendsto (fun n ↦ ∑ j, S n i j*t j) atTop (𝓝 (∑ j, Q i j*t j)) :=
    tendsto_finsetSum _ (fun j _ ↦ (hQ i j).mul_const _)
  have hLim' : Tendsto (fun n ↦ star t ⬝ᵥ (S n *ᵥ t)) atTop (𝓝 (star t ⬝ᵥ (Q *ᵥ t))) :=
    tendsto_finsetSum _ (fun i _ ↦ (hLim i).const_mul (star t i))
  exact ge_of_tendsto' hLim' (fun n ↦ (hS n).dotProduct_mulVec_nonneg t)

end NHBandPoisson
