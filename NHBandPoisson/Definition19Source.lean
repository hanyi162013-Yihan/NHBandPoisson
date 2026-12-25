module

public import NHBandPoisson.CrossoverCenterSourceWeight
public import NHBandPoisson.CrossoverSourceJointPathLimit

/-! The positive bridge and scalar source in Definition 1.9.
The positive path comes from the Cholesky coordinates on the unit interval.
The positive action in the convergence argument takes a real part, which
leaves the complex trace unchanged since the normalized frame is Hermitian. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "G" => ComplexUnitary I
local notation "X" => (C(unitInterval,I → ℝ) × C(unitInterval,I → I → ℂ))
local notation "P" => C(unitInterval,EuclideanSpace ℂ (I×I))
local notation "proj" => Set.projIcc (0:ℝ) 1 zero_le_one

/-- The unnormalized positive path Y, with constant extension beyond its endpoints. -/
def definition19Frame (x : X) (s : ℝ) : M :=
  Matrix.of (crossoverQuadraticGramPath (k+1) x (proj s))

theorem definition19Frame_continuous (x : X) : Continuous (definition19Frame x) :=
  (crossoverQuadraticGramPath (k+1) x).continuous.comp continuous_projIcc

theorem definition19Frame_posDef (x : X) (s : ℝ) : (definition19Frame x s).PosDef :=
  crossoverQuadraticGramPath_posDef (k+1) x (proj s)

/-- The physical tensor coordinates use exactly the normalization F of Definition 1.9. -/
theorem definition19Frame_normalized (x : X) (s : unitInterval) :
    crossoverMeanNormalizedFrame (definition19Frame x) s = (crossoverPhysicalLimitGram x).val s := by
  let Y := crossoverQuadraticGramPath (k+1) x
  let K := crossoverSourceContinuousGramAverage Y
  let B := CFC.sqrt K
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  change B⁻¹ * Matrix.of (Y (proj s)) * B⁻¹ = B⁻¹ * Matrix.of (Y s) * (B⁻¹)ᴴ
  rw [projIcc_of_mem zero_le_one s.property, hB.isHermitian.inv.eq]

theorem definition19Frame_integral (x : X) :
    crossoverMatrixPathIntegral (crossoverMeanNormalizedFrame (definition19Frame x)) = 1 :=
  (crossoverMeanNormalizedFrame_properties (definition19Frame x)
    (definition19Frame_continuous x).continuousOn (fun s _ ↦ definition19Frame_posDef x s)).2.2

theorem definition19_positive_cost (A : M) (x : X) :
    (crossoverSourcePositiveContinuumCost A x : ℂ) =
      crossoverSourcePathIntegral (crossoverSourcePositiveStateTrace A x) := by
  apply Complex.conj_eq_iff_re.mp
  unfold crossoverSourcePathIntegral
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro s _
  exact Complex.conj_eq_iff_re.mpr (crossoverSourcePositiveTrace_ofReal_re A
    (crossoverSourcePositiveStateGram x (proj s))
    (crossoverSourcePositiveStateGram_posDef x (proj s)).isHermitian)

/-- The centered scalar action agrees with the paper's integral of the difference of traces. -/
theorem definition19_source_exponent (a : G) (d : I → ℂ) (A : M) (x : X) (u : P)
    (F : ℝ → M) (U : ℝ → G)
    (hF : ∀ s : unitInterval, F s = (crossoverPhysicalLimitGram x).val s)
    (hU : ∀ s : unitInterval, (U s).val = a.val * crossoverCompactAngularMatrix (u s)) :
    crossoverCenterAngularContinuumAction a d u - (crossoverSourcePositiveContinuumCost A x : ℂ) =
      crossoverPathSourceExponent (Matrix.diagonal d) A F U := by
  let f := crossoverCenterAngularOrbitalTrace a d u
  let g := crossoverSourcePositiveStateTrace A x
  have hf : IntervalIntegrable (fun t : ℝ ↦ f (proj t)) volume 0 1 :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun t : ℝ ↦ g (proj t)) volume 0 1 :=
    (g.continuous.comp continuous_projIcc).intervalIntegrable _ _
  rw [definition19_positive_cost]
  change (∫ s in (0:ℝ)..1, f (proj s)) - (∫ s in (0:ℝ)..1, g (proj s)) = _
  rw [← intervalIntegral.integral_sub hf hg]
  unfold crossoverPathSourceExponent
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have he : (proj t).val = t := by rw [projIcc_of_mem zero_le_one ht]
  have h₁ := hF (proj t)
  have h₂ := hU (proj t)
  rw [he] at h₁ h₂
  dsimp only
  rw [h₁, h₂]
  rfl

theorem definition19_source (a : G) (d : I → ℂ) (A : M) (x : X) (u : P)
    (F : ℝ → M) (U : ℝ → G)
    (hF : ∀ s : unitInterval, F s = (crossoverPhysicalLimitGram x).val s)
    (hU : ∀ s : unitInterval, (U s).val = a.val * crossoverCompactAngularMatrix (u s)) :
    crossoverCenterSourceContinuumWeight a d A (x,u) =
      Complex.exp (crossoverPathSourceExponent (Matrix.diagonal d) A F U) :=
  congrArg Complex.exp (definition19_source_exponent a d A x u F U hF hU)

end NHBandPoisson
