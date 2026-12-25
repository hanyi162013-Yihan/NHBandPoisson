module

public import NHBandPoisson.CrossoverSourceCompactAnchoredPath
public import NHBandPoisson.CrossoverClippedInsertionMean

/-! The anchored orbital action defines a bounded continuous
weight that agrees with its exponential on interpolated loops. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k × Fin k))

def crossoverSourceCompactAnchoredOrbitalWeight {k : ℕ} (a : G[k]) (D : M[k]) :
    BoundedContinuousFunction P[k] ℂ :=
  (crossoverComplexClip (Real.exp (crossoverSourceCompactOrbitalCap D)) (Real.exp_pos _)).compContinuous
    ⟨fun p ↦ Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent a D p),
      Complex.continuous_exp.comp (continuous_crossoverSourceCompactAnchoredOrbitalExponent a D)⟩

theorem norm_crossoverSourceCompactAnchoredOrbitalWeight_le {k : ℕ} (a : G[k])
    (D : M[k]) (p : P[k]) :
    ‖crossoverSourceCompactAnchoredOrbitalWeight a D p‖≤Real.exp (crossoverSourceCompactOrbitalCap D) :=
  norm_crossoverComplexClip_le_radius (Real.exp_pos _) _

theorem continuous_crossoverSourceCompactAnchoredPath_joint {k : ℕ} :
    Continuous (fun z : G[k]×P[k] ↦ crossoverSourceCompactAnchoredPath z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (G[k]×P[k])×unitInterval ↦
    z.1.1.val*crossoverSourceCompactMatrixDecode k (z.1.2 z.2))
  exact (continuous_subtype_val.comp continuous_fst.fst).matrix_mul
    ((crossoverSourceCompactMatrixDecode k).continuous.comp (continuous_fst.snd.eval continuous_snd))

theorem continuous_crossoverSourceCompactAnchoredOrbitalWeight_joint {k : ℕ} (D : M[k]) :
    Continuous (fun z : G[k]×P[k] ↦ crossoverSourceCompactAnchoredOrbitalWeight z.1 D z.2) :=
  (crossoverComplexClip _ (Real.exp_pos _)).continuous.comp
    (Complex.continuous_exp.comp (continuous_crossoverSourcePathIntegral.comp
      ((continuous_crossoverSourceCompactOrbitalReadout D).comp continuous_crossoverSourceCompactAnchoredPath_joint)))

theorem crossoverSourceCompactAnchoredOrbitalWeight_eq_exp_of_norm {k : ℕ} (a : G[k])
    (D : M[k]) (p : P[k]) (h : ∀ s,‖p s‖≤Real.sqrt (k:ℝ)) :
    crossoverSourceCompactAnchoredOrbitalWeight a D p=
      Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent a D p) := by
  apply crossoverComplexClip_eq_self_of_norm_le (Real.exp_pos _)
  change ‖Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent a D p)‖≤_
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
    (norm_crossoverSourceCompactAnchoredOrbitalExponent_le_of_norm a D p h))

theorem crossoverSourceCompactAnchoredOrbitalWeight_eq_exp_of_interpolated {k : ℕ} (a : G[k])
    (D : M[k]) (l : ℕ) (γ : Fin (l+1)→G[k]) :
    crossoverSourceCompactAnchoredOrbitalWeight a D (crossoverCompactBridgeInterpolatedPath l γ)=
      Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent a D (crossoverCompactBridgeInterpolatedPath l γ)) :=
  crossoverSourceCompactAnchoredOrbitalWeight_eq_exp_of_norm a D _ (norm_crossoverCompactBridgeInterpolatedPath_le γ)

end NHBandPoisson
