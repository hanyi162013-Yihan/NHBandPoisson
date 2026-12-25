module

public import NHBandPoisson.CrossoverStationaryQuarticContraction
public import NHBandPoisson.CrossoverPositiveTraceEntryReadout
public import NHBandPoisson.CrossoverGaussianComplexQuartic

/-! The positive quartic mean has a contraction over closed
four-letter walks. The word coefficients are independent of rank. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ (K[k]×Fin 2)

def crossoverPositiveQuarticWordPairing (k : ℕ) (v c : ℝ) (w : Fin 4→Fin 6) (u : Fin 4→Fin k) : ℂ :=
  crossoverGaussianComplexQuarticPairing (crossoverAdjacentFrameCovariance K[k] v c)
    (fun i b ↦ (crossoverPositiveWordEntryIndex (w i) (u i) (u (i+1)) b).swap)
    (fun i b ↦ crossoverPositiveWordEntryWeight (w i) (u i) (u (i+1)) b)

def crossoverPositiveQuarticWalkWeight (k : ℕ) (v c : ℝ) (u : Fin 4→Fin k) : ℝ :=
  let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff 4).coeff
  (∑ w : Fin 4→Fin 6,(Q (crossoverPositiveWordTuple w):ℂ)*crossoverPositiveQuarticWordPairing k v c w u).re

set_option maxHeartbeats 8000000 in
theorem crossoverStationaryQuarticMean_critical_eq_walk_sum (k : ℕ) :
    let v := 3*Real.sqrt 3/2
    let c := (Real.sqrt 3-2)*v
    crossoverStationaryQuarticMean k 0=
      ∑ u : Fin 4→Fin (k+1),crossoverPositiveQuarticWalkWeight (k+1) v c u := by
  intro v c
  let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff 4).coeff
  let A := crossoverAdjacentFrameCovariance K[k+1] v c
  let μ := multivariateGaussian (0:E[k+1]) A
  let p (w : Fin 4→Fin 6) (u : Fin 4→Fin (k+1)) (i : Fin 4) (b : Fin 2) :=
    (crossoverPositiveWordEntryIndex (w i) (u i) (u (i+1)) b).swap
  let a (w : Fin 4→Fin 6) (u : Fin 4→Fin (k+1)) (i : Fin 4) (b : Fin 2) :=
    crossoverPositiveWordEntryWeight (w i) (u i) (u (i+1)) b
  let X (w : Fin 4→Fin 6) (u : Fin 4→Fin (k+1)) (z : E[k+1]) :=
    ∏ i,∑ b,a w u i b*(z (p w u i b):ℂ)
  let Y (u : Fin 4→Fin (k+1)) (z : E[k+1]) :=
    ∑ w : Fin 4→Fin 6,(Q (crossoverPositiveWordTuple w):ℂ)*X w u z
  have hA : A.PosSemidef := by
    have h := posSemidef_crossoverStationaryFrameCovariance K[k+1] (q:=0) le_rfl zero_lt_one
    simpa only [A,v,c,crossoverScalarInfiniteVariance_critical,crossoverScalarARParameter_critical] using h
  have hEntry (z : E[k+1]) (w : Fin 4→Fin 6) (u : Fin 4→Fin (k+1)) (i : Fin 4) :
      let H := crossoverAdjacentPairFrameMap k z
      crossoverPositiveFrameWordLetters H.2 H.1 (w i) (u i) (u (i+1))=
        ∑ b,a w u i b*(z (p w u i b):ℂ) := by
    let W := euclideanCoordinateReadout (Equiv.prodComm (Fin 2) K[k+1]) z
    exact crossoverPositiveFrameWordLetters_eq_real_readout W (w i) (u i) (u (i+1))
  have hPoint (z : E[k+1]) :
      crossoverAdjacentGaussianQuartic k 0 (fun _ ↦ z)=(∑ u,Y u z).re := by
    let H := crossoverAdjacentPairFrameMap k z
    change crossoverFrameQuarticMultilinear k 0 (fun _ ↦ H)=_
    rw [crossoverFrameQuarticMultilinear_eq_coefficient,
      trace_coeff_crossoverFrameChartActionPolynomial_critical_walk_sum H.2 H.1 3 (by decide)]
    apply congrArg Complex.re
    change (∑ w : Fin 4→Fin 6,(Q (crossoverPositiveWordTuple w):ℂ)*
      (∑ u : Fin 4→Fin (k+1),∏ i : Fin 4,crossoverPositiveFrameWordLetters H.2 H.1 (w i) (u i) (u (i+1))))=_
    calc
      _ = ∑ w : Fin 4→Fin 6,(Q (crossoverPositiveWordTuple w):ℂ)*(∑ u,X w u z) := by
        refine Finset.sum_congr rfl fun w _ ↦ congrArg (fun t ↦ (Q (crossoverPositiveWordTuple w):ℂ)*t) ?_
        refine Finset.sum_congr rfl fun u _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        exact hEntry z w u i
      _ = _ := by
        unfold Y
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
  have hX (w : Fin 4→Fin 6) (u : Fin 4→Fin (k+1)) :
      Integrable (X w u) μ ∧ (∫ z,X w u z ∂μ)=crossoverPositiveQuarticWordPairing (k+1) v c w u :=
    integrable_and_integral_prod_crossoverComplexGaussianCoordinates A hA (p w u) (a w u)
  have hY (u : Fin 4→Fin (k+1)) : Integrable (Y u) μ :=
    integrable_finsetSum _ fun w _ ↦ (hX w u).1.const_mul _
  have hI : Integrable (fun z ↦ ∑ u,Y u z) μ := integrable_finsetSum _ fun u _ ↦ hY u
  unfold crossoverStationaryQuarticMean
  rw [crossoverScalarInfiniteVariance_critical,crossoverScalarARParameter_critical]
  change (∫ z,crossoverAdjacentGaussianQuartic k 0 (fun _ ↦ z) ∂μ)=_
  simp_rw [hPoint]
  have hRe := integral_re (𝕜:=ℂ) hI
  change (∫ z,(∑ u,Y u z).re ∂μ)=(∫ z,(∑ u,Y u z) ∂μ).re at hRe
  rw [hRe,integral_finsetSum _ fun u _ ↦ hY u,Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  unfold Y crossoverPositiveQuarticWalkWeight
  rw [integral_finsetSum _ fun w _ ↦ (hX w u).1.const_mul _]
  simp_rw [integral_const_mul,(hX _ u).2]
  rfl

end NHBandPoisson
