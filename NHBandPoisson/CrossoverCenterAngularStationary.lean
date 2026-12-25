module

public import NHBandPoisson.CrossoverCenterAngularLagLimit

/-! The stationary scalar contraction of the actual center angular
trace-log coefficients is minus five sixteenths per unit aspect. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 5500000 in
theorem tsum_crossoverCenterAngularInfiniteTraceLogLag (τ : ℝ) :
    (∑' j : ℤ, crossoverCenterAngularInfiniteTraceLogLag j *
      (crossoverScalarPairLagAverageLimit 0 τ j true true:ℂ)) = ((-5*τ/8:ℝ):ℂ) := by
  let s := Real.sqrt 3
  let r := s-2
  let v := 3*s/2
  let cov (j : ℤ) : ℂ := crossoverScalarPairLagAverageLimit 0 τ j true true
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0≤s := Real.sqrt_nonneg _
  have hr : |r|<1 := by
    unfold r
    rw [abs_lt]
    constructor <;> nlinarith only [hs,hs₀]
  have hP (j : ℤ) : crossoverRankOneInfiniteFlatAugmentedInverse 0 false false j =
      ((r^j.natAbs*v:ℝ):ℂ) := by
    simp [crossoverRankOneInfiniteFlatAugmentedInverse, crossoverRankOneInfiniteFlatEdgeInverse,
      crossoverScalarARParameter_critical, crossoverScalarInfiniteVariance_critical, r, v, s]
  have hCov (j : ℤ) : cov j = ((τ*(r^j.natAbs*v):ℝ):ℂ) := by
    simp [cov, crossoverScalarPairLagAverageLimit, crossoverScalarARParameter_critical,
      crossoverScalarInfiniteVariance_critical, r, v, s]
  let f (d e j : ℤ) : ℝ := r^crossoverScalarEdgeLagDegree d (-e) j
  have hf (d e : ℤ) : Summable (f d e) := by
    apply (summable_crossoverCyclicLagGeometric (abs_nonneg r) hr).of_norm_bounded
    intro j
    simp only [f, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg r) hr.le (by unfold crossoverScalarEdgeLagDegree; omega)
  let P (d e j : ℤ) := crossoverCenterAngularInfinitePair d e j * cov j
  have hPair (d e j : ℤ) : P d e j = ((τ*v^3*f d e j:ℝ):ℂ) := by
    unfold P crossoverCenterAngularInfinitePair f crossoverScalarEdgeLagDegree
    have he : (-e-j).natAbs=(j+e).natAbs := by
      rw [show -e-j= -(j+e) by abel, Int.natAbs_neg]
    rw [hP, hP, hCov, he]
    simp only [pow_add]
    push_cast
    ring
  have hSP (d e : ℤ) : Summable (P d e) := by
    change Summable (fun j ↦ P d e j)
    simp only [hPair]
    exact Complex.ofRealCLM.summable ((hf d e).mul_left (τ*v^3))
  have hSumP (d e : ℤ) (hd : d ∈ Icc (-2:ℤ) 2) (he : -e ∈ Icc (-2:ℤ) 2) :
      (∑' j : ℤ, P d e j) = ((τ*v^3*crossoverScalarEdgeLagFactor r d (-e):ℝ):ℂ) := by
    simp_rw [hPair]
    rw [← Complex.ofReal_tsum, tsum_mul_left, tsum_crossoverScalarEdgeLagKernel hr hd he]
  let Q (j : ℤ) := crossoverCenterAngularInfiniteLag j * cov j
  have hQ (j : ℤ) : Q j = (2/9)^2*P 0 0 j+(2/9)*(1/9)*P 0 1 j +
      (1/9)*(2/9)*P 1 0 j+(1/9)^2*P 1 1 j := by
    unfold Q crossoverCenterAngularInfiniteLag P
    ring
  have hS₀ := (hSP 0 0).mul_left ((2/9:ℂ)^2)
  have hS₁ := (hSP 0 1).mul_left ((2/9:ℂ)*(1/9))
  have hS₂ := (hSP 1 0).mul_left ((1/9:ℂ)*(2/9))
  have hS₃ := (hSP 1 1).mul_left ((1/9:ℂ)^2)
  have hSQ : Summable Q := by
    change Summable (fun j ↦ Q j)
    simp only [hQ]
    exact ((hS₀.add hS₁).add hS₂).add hS₃
  have hSumQ : (∑' j : ℤ, Q j) = ((τ*(-5/8+3*s/4):ℝ):ℂ) := by
    simp_rw [hQ]
    rw [((hS₀.add hS₁).add hS₂).tsum_add hS₃, (hS₀.add hS₁).tsum_add hS₂,
      hS₀.tsum_add hS₁]
    simp only [tsum_mul_left]
    rw [hSumP 0 0 (by norm_num) (by norm_num), hSumP 0 1 (by norm_num) (by norm_num),
      hSumP 1 0 (by norm_num) (by norm_num), hSumP 1 1 (by norm_num) (by norm_num)]
    have hA := crossoverScalarAngularEdgeTraceSquare_eq
    unfold crossoverScalarEdgeTraceSquare crossoverScalarAngularEdgeLinearEntries at hA
    norm_num [List.map, List.sum] at hA
    have hV : v^3/81=s/8 := by
      have hc : s^3=3*s := by rw [pow_succ,hs]
      unfold v
      nlinarith only [hc]
    have hA' : (s/8)*(4*crossoverScalarEdgeLagFactor r 0 0 +
      2*crossoverScalarEdgeLagFactor r 0 (-1) +
      2*crossoverScalarEdgeLagFactor r 1 0+crossoverScalarEdgeLagFactor r 1 (-1)) =
        -5/8+3*s/4 := by
      linear_combination hA
    calc
      _ = ((τ * ((v^3/81)*(4*crossoverScalarEdgeLagFactor r 0 0 +
        2*crossoverScalarEdgeLagFactor r 0 (-1)+
        2*crossoverScalarEdgeLagFactor r 1 0+crossoverScalarEdgeLagFactor r 1 (-1))):ℝ):ℂ) := by
          simp only [neg_zero]
          push_cast
          ring
      _ = _ := by rw [hV, hA']
  let u := (2/9)*crossoverRankOneInfiniteFlatAugmentedInverse 0 false false 0 +
    (1/9)*crossoverRankOneInfiniteFlatAugmentedInverse 0 false false 1
  let A (j : ℤ) : ℂ := if j=0 then u*cov 0 else 0
  have hSA : Summable A := by
    refine summable_of_ne_finset_zero (s:={0}) ?_
    intro j hj
    simp only [A, Finset.mem_singleton] at *
    rw [ite_eq_right hj]
  have hSumA : (∑' j : ℤ, A j) = ((τ*(3*s/4):ℝ):ℂ) := by
    unfold A
    rw [tsum_ite_eq]
    unfold u
    rw [hP, hP, hCov]
    norm_num
    have hv : v^2=27/4 := by unfold v; nlinarith only [hs]
    have hvr : ((v:ℂ)^2)=27/4 := by
      have hc := congrArg Complex.ofReal hv
      push_cast at hc
      exact hc
    calc
      _ = (τ:ℂ)*(v:ℂ)^2*(2+(r:ℂ))/9 := by ring
      _ = _ := by rw [hvr]; unfold r; push_cast; ring
  have hPoint (j : ℤ) : crossoverCenterAngularInfiniteTraceLogLag j * cov j = Q j-A j := by
    unfold crossoverCenterAngularInfiniteTraceLogLag Q A u
    rw [sub_mul]
    by_cases h : j=0 <;> simp [h]
  change (∑' j : ℤ, crossoverCenterAngularInfiniteTraceLogLag j * cov j) = _
  simp_rw [hPoint]
  rw [hSQ.tsum_sub hSA, hSumQ, hSumA, ← Complex.ofReal_sub]
  congr 1
  ring

end NHBandPoisson
