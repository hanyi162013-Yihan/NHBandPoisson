module

public import NHBandPoisson.CrossoverScalarFifthRemainder

/-! The fifth-order remainders of the two scalar actions satisfy
the integrated bound for the filtered Gaussian chart. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverPositiveScalarQuarticRemainderNorm (q p x : ℝ) : ℝ :=
  |crossoverScalarFrameStepEnergy q p x-(crossoverScalarActionQuadratic q p x+
    crossoverScalarActionCubic q p x+crossoverScalarActionQuartic q p x)|

def crossoverCompactScalarQuarticRemainderNorm (q p x : ℝ) : ℝ :=
  let T := crossoverRankOneAngularFactor p x
  ‖Complex.log T+(q:ℂ)*(T⁻¹-1)-
    (Complex.I*((1-q)*(p-x)/3:ℝ)-crossoverScalarActionQuadratic q p x+
      Complex.I*(crossoverScalarActionCubic q p x:ℂ)+crossoverScalarActionQuartic q p x)‖

theorem measurable_crossoverPositiveScalarQuarticRemainderNorm (q : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ crossoverPositiveScalarQuarticRemainderNorm q z.1 z.2) := by
  unfold crossoverPositiveScalarQuarticRemainderNorm crossoverScalarFrameStepEnergy localEnergy
    ratioEnergy neighborhoodRatio crossoverScalarActionQuadratic crossoverScalarActionCubic
    crossoverScalarActionQuartic
  fun_prop

theorem measurable_crossoverCompactScalarQuarticRemainderNorm (q : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ crossoverCompactScalarQuarticRemainderNorm q z.1 z.2) := by
  unfold crossoverCompactScalarQuarticRemainderNorm crossoverRankOneAngularFactor
    crossoverScalarActionQuadratic crossoverScalarActionCubic crossoverScalarActionQuartic
  fun_prop

theorem integral_crossoverScalarQuarticRemainders_le {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ) (s t : ℝ)
    {q : ℝ} (hq : 0≤q) (hq' : q≤1) :
    let X (x : I → ℝ) (i : I) := s*crossoverFilteredInnovation e S w x i+t
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let M := (2:ℝ)^5*(|s|^5*(∑ j ∈ S, |w j|)^5*crossoverStdGaussianAbsMoment 5+|t|^5)
    (∫ x : I → ℝ, ∑ i, crossoverRegularScalarRemainderWeight
      (crossoverPositiveScalarQuarticRemainderNorm q) (X x (e i)) (X x i) ∂μ)
        ≤ (Fintype.card I:ℝ)*(2000*M) ∧
    (∫ x : I → ℝ, ∑ i, crossoverRegularScalarRemainderWeight
      (crossoverCompactScalarQuarticRemainderNorm q) (X x (e i)) (X x i) ∂μ)
        ≤ (Fintype.card I:ℝ)*(2000*M) := by
  intro X μ M
  constructor
  · simpa only [show (2:ℝ)*1000=2000 by norm_num] using
      integral_crossoverRegularScalarRemainderWeight_le e S w s t _
      (measurable_crossoverPositiveScalarQuarticRemainderNorm q) (fun _ _ ↦ abs_nonneg _)
      1000 (by norm_num) (fun _ _ _ hr hr' hp hx ↦
        abs_crossoverPositiveScalarAction_quartic_error_le hq hq' hr hr' hp hx)
  · simpa only [show (2:ℝ)*1000=2000 by norm_num] using
      integral_crossoverRegularScalarRemainderWeight_le e S w s t _
      (measurable_crossoverCompactScalarQuarticRemainderNorm q) (fun _ _ ↦ norm_nonneg _)
      1000 (by norm_num) (fun _ _ _ hr hr' hp hx ↦
        norm_crossoverCompactScalarAction_quartic_error_le hq hq' hr hr' hp hx)

end NHBandPoisson
