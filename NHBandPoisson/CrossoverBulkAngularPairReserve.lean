module

public import NHBandPoisson.CrossoverBulkAngularDefectPrecision
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The ordinary bulk angular factor supplies a fixed quadratic reserve
on every sufficiently small pair, including the pairs at an auxiliary cut. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem abs_trace_re_mul_le_half_hilbertSchmidtSq (X Y : M)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    |(X*Y).trace.re| ≤ (ginibreHilbertSchmidtSq X+ginibreHilbertSchmidtSq Y)/2 := by
  let x := crossoverCompactFrobeniusReadout k X
  let y := crossoverCompactFrobeniusReadout k Y
  rw [← crossoverCompactFrobeniusCoordinates_readout k X hX,
    ← crossoverCompactFrobeniusCoordinates_readout k Y hY,
    trace_re_crossoverCompactFrobeniusCoordinates_mul,
    ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates,
    ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
  change |∑ p,x p*y p| ≤ ((∑ p,(x p)^2)+(∑ p,(y p)^2))/2
  refine abs_le.mpr ⟨?_,?_⟩
  · have h : (∑ p,x p*y p) ≥ ∑ p,-((x p)^2+(y p)^2)/2 := by
      exact Finset.sum_le_sum fun p _ => by nlinarith only [sq_nonneg (x p+y p)]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib] at h
    linarith only [h]
  · have h : (∑ p,x p*y p) ≤ ∑ p,((x p)^2+(y p)^2)/2 := by
      exact Finset.sum_le_sum fun p _ => by nlinarith only [sq_nonneg (x p-y p)]
    rwa [← Finset.sum_div, Finset.sum_add_distrib] at h

theorem crossoverBulkAngularPairQuadratic_lower (X Y : M) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) {δ q : ℝ} (hδ₀ : 0≤δ) (hδ : δ≤1) (hq : 0≤q) (hB : q≤1-δ) :
    (δ/18)*(ginibreHilbertSchmidtSq X+ginibreHilbertSchmidtSq Y) ≤
      crossoverBulkAngularPairQuadratic q X Y := by
  let s := ginibreHilbertSchmidtSq X+ginibreHilbertSchmidtSq Y
  have hs : 0≤s := add_nonneg (ginibreHilbertSchmidtSq_nonneg' _) (ginibreHilbertSchmidtSq_nonneg' _)
  have hCoef : δ≤2-q-|1-2*q| := by
    by_cases h : 0≤1-2*q
    · rw [abs_of_nonneg h]
      linarith only [hδ,hq]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      linarith only [hδ₀,hB]
  have hPair := mul_le_mul_of_nonneg_left (abs_trace_re_mul_le_half_hilbertSchmidtSq X Y hX hY)
    (abs_nonneg (1-2*q))
  have hProd := (neg_abs_le ((1-2*q)*(X*Y).trace.re))
  rw [abs_mul] at hProd
  have hScale := mul_le_mul_of_nonneg_right hCoef hs
  change δ/18*s ≤ (2-q)/18*s+(1-2*q)/9*(X*Y).trace.re
  change |1-2*q| * |(X*Y).trace.re| ≤ |1-2*q| * (s/2) at hPair
  linarith only [hScale,hPair,hProd]

set_option maxHeartbeats 3800000 in
theorem exists_crossoverBulkOrdinaryAngularSiteWeight_le_pair_reserve (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ (X Y : M) (hX : X.IsHermitian) (hY : Y.IsHermitian),
      ginibreMatrixOperatorNorm X≤r → ginibreMatrixOperatorNorm Y≤r →
      ∀ q : ℝ, 0≤q → q≤1-δ → ∀ n : ℕ,
      crossoverBulkOrdinaryAngularSiteWeight q n (ginibreOrdinaryAngularSiteMatrix X Y) ≤
        Real.exp (-(δ/36)*(n:ℝ)*(ginibreHilbertSchmidtSq X+ginibreHilbertSchmidtSq Y)) := by
  obtain ⟨r₀,C,hr₀,hC,H⟩ := exists_crossoverBulkOrdinaryAngularSiteWeight_le_pair_quartic hk
  let r := min r₀ (Real.sqrt (δ/(36*C*(k:ℝ)^2)))
  have hDen : 0<36*C*(k:ℝ)^2 := by exact mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr hk) _)
  refine ⟨r, lt_min hr₀ (Real.sqrt_pos_of_pos (div_pos hδ hDen)), ?_⟩
  intro X Y hX hY hx hy q hq hBulk n
  have hR (Z : M) (hZ : ginibreMatrixOperatorNorm Z≤r) :
      C*ginibreMatrixOperatorNorm Z^4≤(δ/36)*ginibreHilbertSchmidtSq Z := by
    have hNorm : 0≤ginibreMatrixOperatorNorm Z := norm_nonneg _
    have hSq := pow_le_pow_left₀ hNorm (hZ.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (div_nonneg hδ.le hDen.le)] at hSq
    have hOp := pow_le_pow_left₀ hNorm (ginibreMatrixOperatorNorm_le_hilbertSchmidt Z) 2
    rw [mul_pow,Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' _)] at hOp
    have hMul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hDen).mp hSq)
      (sq_nonneg (ginibreMatrixOperatorNorm Z))
    have hScale := mul_le_mul_of_nonneg_left hOp hδ.le
    apply le_of_mul_le_mul_left _ (show 0<(k:ℝ)^2 from pow_pos (Nat.cast_pos.mpr hk) _)
    linarith only [hMul,hScale]
  refine (H X Y hX hY (hx.trans (min_le_left _ _)) (hy.trans (min_le_left _ _))
    q hq (hBulk.trans (sub_le_self _ hδ.le)) n).trans (Real.exp_le_exp.mpr ?_)
  have hQ := crossoverBulkAngularPairQuadratic_lower X Y hX hY hδ.le hδ₁ hq hBulk
  have hTotal := mul_le_mul_of_nonneg_left (sub_nonneg.mpr
    ((add_le_add (hR X hx) (hR Y hy)).trans
      (show _ ≤ crossoverBulkAngularPairQuadratic q X Y -
        (δ/36)*(ginibreHilbertSchmidtSq X+ginibreHilbertSchmidtSq Y) by linarith only [hQ])))
    (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hTotal]

end NHBandPoisson
