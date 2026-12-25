module

public import NHBandPoisson.CrossoverSourceCompactTraceWindingLimit
public import NHBandPoisson.CrossoverRankOneWindingPhase

/-! The exact linear angular term of the flat determinant has the
winding sign from the limiting compact path. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

theorem exp_crossoverSourceCompactDecodedFlatPhase_eq_windingSign {k l : ℕ} (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (X : V[k,l])
    (hClosed : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1) :
    Complex.exp (ginibreFlatAngularTraceCoefficient l k a*(-Complex.I)*
      ∑ i,( (ginibreCyclicCoordinateMatrix X i).trace.re:ℂ)) =
      (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop X hClosed)) := by
  let m := crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop X hClosed)
  rw [ginibreFlatAngularTraceCoefficient_eq_half k a hG,← Complex.ofReal_sum,
    crossoverSourceCompactDecodedTraceLoop_winding X hClosed]
  change Complex.exp (((k:ℂ)/2)*(-Complex.I)*(((m:ℝ)*(2*Real.pi):ℝ):ℂ))=(-1:ℂ)^((k:ℤ)*m)
  rw [show ((k:ℂ)/2)*(-Complex.I)*(((m:ℝ)*(2*Real.pi):ℝ):ℂ)=
    ((-((k:ℤ)*m)):ℂ)*((Real.pi:ℂ)*Complex.I) by push_cast; ring]
  calc
    _ = Complex.exp ((Real.pi:ℂ)*Complex.I)^(-((k:ℤ)*m)) :=
      by simpa only [Int.cast_neg,Int.cast_mul] using
        Complex.exp_int_mul ((Real.pi:ℂ)*Complex.I) (-((k:ℤ)*m))
    _ = _ := by rw [Complex.exp_pi_mul_I,_root_.zpow_neg,← _root_.inv_zpow,inv_neg,inv_one]

theorem eventually_exp_crossoverSourceCompactDecodedFlatPhase_eq_determinantWindingSign {k : ℕ}
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (a : ℕ→ℂ) (hG : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) (a n)).det)
    (X : ∀ n,V[k,l n]) (hClosed : ∀ n,ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n))=1)
    (p : CrossoverSourceCompactBasedLoop k)
    (hPath : Tendsto (fun n ↦ crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (X n))) atTop (𝓝 p.val))
    (hTrace : ∀ ε>0,∀ᶠ n in atTop,∀ i, |(ginibreCyclicCoordinateMatrix (X n) i).trace.re|≤ε) :
    ∀ᶠ n in atTop,Complex.exp (ginibreFlatAngularTraceCoefficient (l n) k (a n)*(-Complex.I)*
      ∑ i,((ginibreCyclicCoordinateMatrix (X n) i).trace.re:ℂ)) =
      (-1:ℂ)^((k:ℤ)*crossoverSourceCompactDeterminantWinding p) := by
  filter_upwards [hG,
    eventually_crossoverSourceCompactDecodedTraceLoop_winding_eq_of_path_limit l hl X hClosed p hPath hTrace]
    with n hn hW
  rw [exp_crossoverSourceCompactDecodedFlatPhase_eq_windingSign (a n) hn (X n) (hClosed n),hW]

end NHBandPoisson
