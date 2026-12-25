module

public import NHBandPoisson.GinibreMicroscopicDividedUnits
public import NHBandPoisson.GinibreOrbitalDividedDensity
public import NHBandPoisson.RingGinibreSchurCorrelationData
public import NHBandPoisson.CrossoverMicroscopicGeometry

/-! The original divided-density calibration is exactly the affine
unfolding normalization used by the factorial intensity. -/

@[expose] public noncomputable section

namespace NHBandPoisson

set_option maxHeartbeats 4800000 in
theorem ringGinibreSchurDividedDensity_eq_calibrated
    {W L k : ℕ} (hW : 0<W) (hL : 0<L) (hk : k≤W) (a : ℂ) (u : Fin k→ℂ) :
    let d := schurFlagRingLayout (ringGinibreSchurSizeEq hW hL) (ringGinibreSchurComplementSizeEq hW hL hk)
    let p := schurFlagRingPivots d hk
    let z (i : Fin k) := crossoverMicroscopicTestPoint L W a (u i)
    ringGinibreSchurDividedDensity W L k a u =
      (schurFlagFiniteDividedDensity d p z).toReal/ginibreMicroscopicDividedScale k (W*L) /
        ginibreOrbitalCorrelationConstant k := by
  intro d p z
  let N := W*L
  let j := ginibreTriangularDimension k
  let c := ginibreOrbitalCorrelationConstant k
  let s := ginibreUnfoldingScale W L
  let D := (schurFlagFiniteDividedDensity d p z).toReal
  have hN : 0<N := Nat.mul_pos hW hL
  have hS : s^2=(N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hZ : (fun i : Fin k ↦ a+s⁻¹ • u i)=z := by
    funext i
    rw [Complex.real_smul]
    unfold z s ginibreUnfoldingScale crossoverMicroscopicTestPoint
    rw [Nat.cast_mul,mul_comm (W:ℝ)]
  have hExp : k*(k+1)=2*(k+j) := by
    have h := two_mul_ginibreTriangularDimension_add k
    unfold j
    rw [Nat.mul_add,Nat.mul_one]
    omega
  unfold ringGinibreSchurDividedDensity
  rw [dite_eq_left ⟨hW,hL,hk⟩]
  change s⁻¹^(k*(k+1))*(schurFlagFiniteDividedDensity d p (fun i ↦ a+s⁻¹ • u i)).toReal=
    D/ginibreMicroscopicDividedScale k N/c
  rw [hZ,hExp,pow_mul,inv_pow,hS]
  unfold ginibreMicroscopicDividedScale
  change ((N:ℝ)⁻¹)^(k+j)*D=D/((N:ℝ)^(k+j)/c)/c
  rw [inv_pow,div_div,div_mul_cancel₀ _ (ginibreOrbitalCorrelationConstant_pos k).ne',div_eq_mul_inv,mul_comm]

theorem ginibreCorrelationErrorScale_eq_sqrt_ratio {W L : ℕ} (hW : 0<W) :
    ginibreCorrelationErrorScale W L=Real.sqrt ((L:ℝ)/(W:ℝ)) := by
  have hw : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  unfold ginibreCorrelationErrorScale ginibreUnfoldingScale
  refine (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) hw.le) (Real.sqrt_nonneg _)).mp ?_
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (by positivity),Nat.cast_mul]
  field_simp

end NHBandPoisson
