module

public import NHBandPoisson.RingGinibreDividedContinuity

/-! The physical factorial density and its affine rescaling in equation
(1.3). A single continuous physical density works at every center,
including when two or more arguments coincide. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k W L : ℕ}

/-- The left side of equation (1.3), for a physical factorial density ρ. -/
def expandedGinibreRescaledDensity (W L : ℕ) (ρ : (Fin k → ℂ) → ℝ) (a : ℂ) (u : Fin k → ℂ) :=
  ρ (fun i ↦ a + u i / (Real.sqrt ((W*L:ℕ):ℝ) : ℂ)) / ((W*L:ℕ):ℝ)^k

private theorem expanded_ginibre_rescale (J : (Fin k → ℂ) → ℝ) (a : ℂ) (u : Fin k → ℂ) :
    let s := ginibreUnfoldingScale W L
    expandedGinibreRescaledDensity W L (fun x ↦ squaredVandermonde x * J x) a u =
      squaredVandermonde u * (s⁻¹^(k*(k+1)) * J (fun i ↦ a + s⁻¹ • u i)) := by
  intro s
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hu : (fun i ↦ a + u i / (Real.sqrt ((W*L:ℕ):ℝ) : ℂ)) =
      (fun i ↦ a + s⁻¹ • u i) := by
    funext i
    rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    rfl
  have he : k*(k+1) = 2*k+k*(k-1) := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hN : ((W*L:ℕ):ℝ)^k = s^(2*k) := by
    rw [pow_mul,show s^2 = ((W*L:ℕ):ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [expandedGinibreRescaledDensity,hu,squaredVandermonde_translate_smul u
    (inv_nonneg.mpr hs),hN,div_eq_mul_inv,← inv_pow,he,pow_add]
  ring

attribute [local irreducible] schurFlagFiniteDividedDensity

/-- For sufficiently large width, ρ is a continuous nonnegative density
of the physical factorial intensity. Its rescaling agrees pointwise
with the microscopic Schur formula, simultaneously at every center. -/
theorem expanded_ginibre_physical_density (hL : 3 ≤ L) (hW : schurFlagRegularityMinWidth k ≤ W) :
    ∃ ρ : (Fin k → ℂ) → ℝ, Continuous ρ ∧ (∀ z, 0 ≤ ρ z) ∧
      bandSpectralFactorialIntensity (matrixLaw W L) k 1 0 =
        volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) ∧
      ∀ a : ℂ, expandedGinibreRescaledDensity W L ρ a = ringGinibreSchurDensity W L k a := by
  have hW' : 0 < W := by unfold schurFlagRegularityMinWidth at hW; omega
  have hL' : 0 < L := by omega
  have hkw : k ≤ W := by unfold schurFlagRegularityMinWidth at hW; omega
  let h := ringGinibreSchurSizeEq hW' hL'
  let hkm := ringGinibreSchurComplementSizeEq hW' hL' hkw
  let d := schurFlagRingLayout h hkm
  let q := schurFlagRingPivots d hkw
  obtain ⟨J,hJ,hJC,⟨_,hEq⟩,hD⟩ :=
    bandSpectralFactorialIntensity_finite_continuous_flagFormula h hkm hL hW
  have hreal (z : Fin k → ℂ) : (schurFlagFiniteDividedDensity d q z).toReal = J z := by
    have h₁ : ENNReal.ofReal (J z) = schurFlagFiniteDividedDensity d q z := hEq z
    rw [← h₁,ENNReal.toReal_ofReal (hJ z)]
  refine ⟨fun z ↦ squaredVandermonde z * J z,(continuous_squaredVandermonde k).mul hJC,
    fun z ↦ mul_nonneg (sq_nonneg _) (hJ z),hD,?_⟩
  intro a
  funext u
  rw [expanded_ginibre_rescale,ringGinibreSchurDensity]
  congr 1
  unfold ringGinibreSchurDividedDensity
  rw [dite_eq_left ⟨hW',hL',hkw⟩]
  exact congrArg (fun t : ℝ ↦ (ginibreUnfoldingScale W L)⁻¹^(k*(k+1)) * t)
    (hreal (fun i ↦ a + (ginibreUnfoldingScale W L)⁻¹ • u i)).symm

/-- The kernel determinant is real. This identifies the limit density
with the determinant in (1.3) as a complex number. -/
theorem expanded_ginibre_kernel_det (u : Fin k → ℂ) :
    (ginibreFactorialDensity u : ℂ) = (ginibreKernelMatrix u).det := by
  unfold ginibreFactorialDensity
  apply Complex.conj_eq_iff_re.mp
  have h := congrArg Matrix.det (ginibreKernelMatrix_posSemidef u).isHermitian.eq
  rw [Matrix.det_conjTranspose,Complex.star_def] at h
  exact h

end NHBandPoisson
