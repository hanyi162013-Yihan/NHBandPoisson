module

public import NHBandPoisson.RingGinibreSchurCorrelationData
public import NHBandPoisson.SchurFlagCoareaRegularity
public import NHBandPoisson.GinibreOrbitalDividedDensity

/-! The divided microscopic band density is continuous through
eigenvalue collisions once the width exceeds a fixed rank threshold. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 5200000 in
theorem exists_continuous_ringGinibreSchurDividedDensity (k : ℕ) :
    ∃ W₀ : ℕ,∀ {W L : ℕ},W₀≤W → 3≤L → ∀ a : ℂ,
      Continuous (ringGinibreSchurDividedDensity W L k a) := by
  let w := Module.finrank ℝ (HermitianMatrixCoordinates k)+k+1
  refine ⟨6*w,?_⟩
  intro W L hW₀ hL a
  have hw : 0<w := by unfold w; omega
  have hW : 0<W := by omega
  have hpL : 0<L := by omega
  have hkw : k≤2*w := by unfold w; omega
  have hk : k≤W := by omega
  have hSize : Module.finrank ℝ (HermitianMatrixCoordinates k)<w+k := by unfold w; omega
  let d := schurFlagRingLayout (ringGinibreSchurSizeEq hW hpL) (ringGinibreSchurComplementSizeEq hW hpL hk)
  let q := schurFlagRingPivots d hk
  let s := ginibreUnfoldingScale W L
  have hHaar := lintegral_schurFlagHaarCovarianceReciprocal_ne_top d hL hW₀ hkw hSize
  have hCont := continuous_schurFlagFiniteDividedDensity_of_HaarMoment d q hW hHaar
  have hReal : Continuous (fun z ↦ (schurFlagFiniteDividedDensity d q z).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (ENNReal.continuousAt_toReal (schurFlagFiniteDividedDensity_ne_top_of_HaarMoment d q hW hHaar z)).comp
      hCont.continuousAt
  let F (x : Fin k→ℂ) (i : Fin k) := a+s⁻¹ • x i
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    have h : Continuous (fun x : Fin k→ℂ ↦ x i) := continuous_apply i
    exact (h.const_smul s⁻¹).const_add a
  have hEq : ringGinibreSchurDividedDensity W L k a=
      (fun x ↦ s⁻¹^(k*(k+1))*(schurFlagFiniteDividedDensity d q (F x)).toReal) := by
    funext x
    unfold ringGinibreSchurDividedDensity
    rw [dite_eq_left ⟨hW,hpL,hk⟩]
  rw [hEq]
  exact (hReal.comp hF).const_mul (s⁻¹^(k*(k+1)))

theorem ringGinibreSchurDensity_abs_sub_eq_vandermonde_mul_divided
    (W L k : ℕ) (a : ℂ) (u : Fin k→ℂ) :
    |ringGinibreSchurDensity W L k a u-ginibreFactorialDensity u|=
      squaredVandermonde u*|ringGinibreSchurDividedDensity W L k a u-ginibreDividedFactorialDensity u| := by
  rw [ringGinibreSchurDensity,ginibreFactorialDensity_eq_squaredVandermonde_mul_divided,
    ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]

end NHBandPoisson
