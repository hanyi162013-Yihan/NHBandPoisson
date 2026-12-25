module

public import NHBandPoisson.CrossoverConeRadialHeatEquation
public import NHBandPoisson.GinibreDenseCoareaConstant

/-! The radial heat kernel has a continuous expression through
logarithmic eigenvalue collisions. Its value at the identity gives
the exact Gaussian tangent factor and exponential Weyl penalty. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverConePositiveRootCount (k : ℕ) : ℕ :=
  ∑ i : Fin k, (Finset.Ioi i).card

theorem crossoverConePositiveRootCount_eq_triangularDimension (k : ℕ) :
    crossoverConePositiveRootCount k = ginibreTriangularDimension k := by
  unfold crossoverConePositiveRootCount ginibreTriangularDimension
  calc
    (∑ i : Fin k, (Finset.Ioi i).card) = ∑ i : Fin k, i.rev.val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.card_Ioi, Fin.val_rev]
      omega
    _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin k ↦ i.val)

def crossoverConeContinuousRadialHeatKernel {k : ℕ} (T : ℝ) (x y : Fin k → ℝ) : ℝ :=
  (crossoverConeGaussianOrbitalFactor T x y /
    (ginibreWeylGaussianMass k * T ^ crossoverConePositiveRootCount k)) *
    crossoverConeRadialHeatFactor T x y

theorem continuous_crossoverConeContinuousRadialHeatKernel {k : ℕ} (T : ℝ) :
    Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      crossoverConeContinuousRadialHeatKernel T p.1 p.2) := by
  have hFactor : Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      crossoverConeGaussianOrbitalFactor T p.1 p.2) := by
    unfold crossoverConeGaussianOrbitalFactor
    fun_prop
  exact (hFactor.div_const _).mul (continuous_crossoverConeRadialHeatFactor T)

theorem crossoverConeContinuousRadialHeatKernel_eq_of_strictMono {k : ℕ} {T : ℝ}
    (hT : 0 < T) {x y : Fin k → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    crossoverConeContinuousRadialHeatKernel T x y = crossoverConeRadialHeatKernel T x y := by
  rw [crossoverConeRadialHeatKernel_eq_radialDensity_div_volume,
    crossoverConeWeylRadialDensity_div_denominator_sq hT hx hy]
  rfl

theorem crossoverConeContinuousRadialHeatKernel_zero {k : ℕ} (T : ℝ) :
    crossoverConeContinuousRadialHeatKernel T (0 : Fin k → ℝ) 0 =
      (Real.sqrt (2 * Real.pi * T))⁻¹ ^ k /
        (ginibreWeylGaussianMass k * T ^ crossoverConePositiveRootCount k) *
      Real.exp (-T * ginibreWeylZeroEnergy k / 2) := by
  simp [crossoverConeContinuousRadialHeatKernel, crossoverConeGaussianOrbitalFactor]

/-- The conversion from the flat Weyl density to the usual Hermitian
Frobenius normalization in radial coordinates. -/
def crossoverConeRadialVolumeScale (k : ℕ) : ℝ :=
  (2 * Real.pi) ^ crossoverConePositiveRootCount k / ginibreWeylGaussianMass k

theorem crossoverConeContinuousRadialHeatKernel_zero_frobenius {k : ℕ} {T : ℝ} (hT : 0 < T) :
    crossoverConeContinuousRadialHeatKernel T (0 : Fin k → ℝ) 0 / crossoverConeRadialVolumeScale k =
      (Real.sqrt (2 * Real.pi * T))⁻¹ ^ (k * k) *
        Real.exp (-T * ginibreWeylZeroEnergy k / 2) := by
  let b := crossoverConePositiveRootCount k
  let s := Real.sqrt (2 * Real.pi * T)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : s ^ 2 = 2 * Real.pi * T := Real.sq_sqrt (by positivity)
  have hb : 2 * b + k = k * k := by
    unfold b
    rw [crossoverConePositiveRootCount_eq_triangularDimension, two_mul_ginibreTriangularDimension_add]
  have hM := (ginibreWeylGaussianMass_pos k).ne'
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  rw [crossoverConeContinuousRadialHeatKernel_zero, crossoverConeRadialVolumeScale, ← hb]
  change (s⁻¹ ^ k / (ginibreWeylGaussianMass k * T ^ b) *
      Real.exp (-T * ginibreWeylZeroEnergy k / 2)) /
        ((2 * Real.pi) ^ b / ginibreWeylGaussianMass k) =
    s⁻¹ ^ (2 * b + k) * Real.exp (-T * ginibreWeylZeroEnergy k / 2)
  rw [pow_add, pow_mul]
  simp only [inv_pow, hsq, mul_pow]
  field_simp

end NHBandPoisson
