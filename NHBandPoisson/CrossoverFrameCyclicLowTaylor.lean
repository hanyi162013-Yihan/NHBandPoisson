module

public import NHBandPoisson.CrossoverFrameChartFifthProbability
public import NHBandPoisson.GinibreFrameAdditiveClosure
public import NHBandPoisson.GinibreFrameLocalRemainder
public import NHBandPoisson.QuadraticRingEnergyVariation

/-! The constant and linear terms cancel around the cycle, and the
quadratic Taylor term is the exact reference energy. -/

@[expose] public noncomputable section

open Asymptotics Filter Matrix Polynomial
open scoped Topology

namespace NHBandPoisson

variable {k L : ℕ}
local notation "X" => HermitianMatrixCoordinates (k + 1)
local notation "back" => Equiv.symm (finRotate L)

theorem ginibrePositiveFrameQuadratic_smul (q s : ℝ) (x : Fin L → X) :
    ginibrePositiveFrameQuadratic q (s • x) = s ^ 2 * ginibrePositiveFrameQuadratic q x := by
  have h (p : GinibreHermitianComponent (k + 1)) :
      (fun i ↦ ginibreHermitianTangentComponent ((s • x) i) p) =
        s • (fun i ↦ ginibreHermitianTangentComponent (x i) p) := by
    funext i
    exact (ginibreHermitianTangentComponentLinear p).map_smul s (x i)
  simp only [ginibrePositiveFrameQuadratic_eq_scalar, h, quadraticRingEnergy_smul, Finset.mul_sum]

theorem sum_ginibreFramePairTangentModel_eq (q : ℝ) (x : Fin L → X) :
    (∑ i, ginibreFramePairTangentModel q (x i, x (back i))) = ginibrePositiveFrameQuadratic q x := by
  let a (i : Fin L) := (ginibreFramePairLeftDeviation (x i)).trace.re
  let b (i : Fin L) := (ginibreFramePairRightDeviation (x i)).trace.re
  let y (i : Fin L) := hermitianMatrixOfCoordinates (x i)
  have hab (i : Fin L) : a i = b i := by
    unfold a b ginibreFramePairLeftDeviation ginibreFramePairRightDeviation
    rw [trace_sub, trace_sub, trace_mul_comm]
  have hSq {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hA : A.IsHermitian) :
      (A * A).trace.re = ginibreComplexFrobeniusSq A := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re, hA.eq]
  have hY (i : Fin L) : (y i).IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  have hDiff (i : Fin L) : y i - y (back i) = hermitianMatrixOfCoordinates (x i - x (back i)) :=
    ((hermitianMatrixOfCoordinatesLinear (k + 1)).map_sub _ _).symm
  have hTerm (i : Fin L) :
      ginibreFramePairTangentModel q (x i, x (back i)) =
        ((1 - q) / 3) * (b i - b (back i) + ginibreComplexFrobeniusSq (y (back i))) +
          ((2 * q - 1) / 18) * ginibreComplexFrobeniusSq (y i - y (back i)) := by
    change ((1 - q) / 3) * (a i - b (back i) + (y (back i) * y (back i)).trace.re) +
      ((2 * q - 1) / 18) * ((y i - y (back i)) * (y i - y (back i))).trace.re = _
    rw [hab i, hSq (hY _), hSq ((hY _).sub (hY _))]
  simp_rw [hTerm, hDiff]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Equiv.sum_comp back b, sub_self, zero_add,
    Equiv.sum_comp back (fun i ↦ ginibreComplexFrobeniusSq (y i))]
  rfl

theorem isBigO_crossoverCyclicFramePairRemainder {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : Fin L → X) :
    (fun t : ℝ ↦ ∑ i, ginibreFramePairRemainder q (t • x i, t • x (back i))) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
  refine (IsBigO.sum (s := Finset.univ) (fun i _ ↦ ?_)).congr_left
    (fun t ↦ Finset.sum_apply _ _ _)
  let p := (x i, x (back i))
  have hc : Continuous (fun t : ℝ ↦ t • p) := continuous_id.smul continuous_const
  have hT : Tendsto (fun t : ℝ ↦ t • p) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (hc.continuousAt (x := 0)).tendsto
  have h := (isBigO_ginibreFramePairRemainder (k := k) hq hq').comp_tendsto hT
  obtain ⟨C, hC⟩ := h.isBigOWith
  refine IsBigO.of_bound (C * ‖p‖ ^ 3) ?_
  filter_upwards [hC.bound] with t ht
  change ‖ginibreFramePairRemainder q (t • p)‖ ≤ C * ‖‖t • p‖ ^ 3‖ at ht
  have hNorm : ‖‖t • p‖ ^ 3‖ = ‖t • p‖ ^ 3 := Real.norm_of_nonneg (by positivity)
  rw [hNorm, norm_smul, mul_pow] at ht
  change ‖ginibreFramePairRemainder q (t • p)‖ ≤ (C * ‖p‖ ^ 3) * ‖t ^ 3‖
  rw [norm_pow]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ht

theorem sum_crossoverFrameChartLowTaylor_eq {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : Fin L → X) {j : ℕ} (hj : j < 3) :
    (∑ i, ((crossoverFrameChartActionPolynomial q (x (back i)) (x i)).coeff j).trace.re) =
      if j = 2 then ginibrePositiveFrameQuadratic q x else 0 := by
  let a (j : ℕ) := ∑ i, ((crossoverFrameChartActionPolynomial q (x (back i)) (x i)).coeff j).trace.re
  let P : Polynomial ℝ := ∑ j ∈ Finset.range 5, monomial j (a j)
  let Q : Polynomial ℝ := monomial 2 (ginibrePositiveFrameQuadratic q x)
  let A (t : ℝ) := ∑ i, ginibreFramePairAction q (t • x i, t • x (back i))
  have hA : (fun t : ℝ ↦ A t - Q.eval t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    refine (isBigO_crossoverCyclicFramePairRemainder hq hq' x).congr_left fun t ↦ ?_
    simp only [ginibreFramePairRemainder, Finset.sum_sub_distrib, A, Q, Polynomial.eval_monomial]
    rw [show (∑ i, ginibreFramePairTangentModel q (t • x i, t • x (back i))) =
        ginibrePositiveFrameQuadratic q (t • x) from sum_ginibreFramePairTangentModel_eq q (t • x),
      ginibrePositiveFrameQuadratic_smul, mul_comm]
  have hC : (fun t : ℝ ↦ A t - P.eval t) =O[𝓝 0] (fun t : ℝ ↦ (t : ℂ) ^ 5) := by
    refine (isBigO_cyclicFramePairAction_sub_degree_four hq hq' back x).congr_left fun t ↦ ?_
    unfold P a A
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _))
  have hPow : (fun t : ℝ ↦ (t : ℂ) ^ 5) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    have ht' : ‖t‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using ht : ‖t‖ < 1).le
    simp only [norm_pow, Complex.norm_real, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) ht' (by decide)
  have hSub : (fun t : ℝ ↦ (P - Q).eval t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    refine (hA.sub (hC.trans hPow)).congr_left fun t ↦ ?_
    rw [Polynomial.eval_sub]
    ring
  have hJ := coeff_eq_zero_of_polynomial_eval_isBigO_pow (P - Q) 3
    (hSub.mono nhdsWithin_le_nhds) j hj
  have hp : P.coeff j = a j := by
    unfold P
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Polynomial.coeff_monomial, hij]
    · intro hi
      exact (hi (Finset.mem_range.mpr (by omega))).elim
  rw [Polynomial.coeff_sub, hp, sub_eq_zero] at hJ
  simpa only [Q, Polynomial.coeff_monomial, eq_comm (a := 2)] using hJ

end NHBandPoisson
