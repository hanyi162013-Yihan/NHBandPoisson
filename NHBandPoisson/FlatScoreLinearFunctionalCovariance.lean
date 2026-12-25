module

public import NHBandPoisson.FlatScoreFiniteCovariance

/-! Matrices of covariances obtained by inverse-Hessian directions
for continuous linear readouts of ring increments are positive semidefinite. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem flatScoreLinearFunctional_covariance_comm
    {L : ℕ} {q : ℝ} (F G : RingIncrements L →L[ℝ] ℝ) (v w : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ p, v.val p*flatScoreLinear q L y.val p) = F y)
    (hw : ∀ y : RingIncrements L, (∑ p, w.val p*flatScoreLinear q L y.val p) = G y) :
    G v = F w := by
  rw [← hw v,← hv w,flatScoreLinear_symmetric]

theorem posSemidef_flatScoreLinearFunctionalCovariance {ι : Type*} [Fintype ι]
    {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1-(1/2:ℝ))
    (F : ι → RingIncrements L →L[ℝ] ℝ) (v : ι → RingIncrements L)
    (hRep : ∀ i (y : RingIncrements L),
      (∑ p, (v i).val p*flatScoreLinear q L y.val p) = F i y) :
    Matrix.PosSemidef (fun i a ↦ F a (v i) : Matrix ι ι ℝ) := by
  have hSym (i a : ι) : F a (v i) = F i (v a) :=
    flatScoreLinearFunctional_covariance_comm (F i) (F a) (v i) (v a) (hRep i) (hRep a)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i a
    exact hSym a i
  intro t
  let w : RingIncrements L := ∑ i, t i • v i
  have hw (p : Fin L) : w.val p = ∑ i, t i*(v i).val p := by
    change ringCoordinateEval p (∑ i, t i • v i) = _
    rw [map_sum]
    rfl
  have hEnergy : (∑ p, w.val p*flatScoreLinear q L w.val p) = ∑ i, t i*F i w := calc
    _ = ∑ p, ∑ i, t i*((v i).val p*flatScoreLinear q L w.val p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hw,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,hRep]
  have hN := quadraticRingEnergy_nonneg hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hBulk w.val
  change 0 ≤ (∑ i : ι, t i*(∑ a : ι, F a (v i)*t a))
  calc
    0 ≤ ∑ p, w.val p*flatScoreLinear q L w.val p := by
      change 0 ≤ (∑ p, w.val p*flatScoreLinear q L w.val p)/2 at hN
      linarith only [hN]
    _ = ∑ i : ι, t i*(∑ a : ι, F a (v i)*t a) := by
      rw [hEnergy]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hFw : F i w = ∑ a, t a*F i (v a) := by
        unfold w
        rw [map_sum]
        simp only [map_smul,smul_eq_mul]
      rw [hFw]
      congr 1
      exact Finset.sum_congr rfl (fun a _ ↦ by rw [hSym i a,mul_comm])

end NHBandPoisson
