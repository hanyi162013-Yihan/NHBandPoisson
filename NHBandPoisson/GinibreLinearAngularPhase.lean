module

public import NHBandPoisson.GinibreCyclicAngularVariance
public import NHBandPoisson.GinibreAngularFilterUniform

/-! The imaginary part of the exact cubic logarithm on the linear
inverse chart is a scalar multiple of the cyclic mixed cubic. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem ginibreAngularMixedCubic_smul_smul (c : ℝ) (X Y : M) :
    ginibreAngularMixedCubic (c • X) (c • Y) = c^3 • ginibreAngularMixedCubic X Y := by
  have hXY : (c • X)*(c • Y)^2 = (c^3) • (X*Y^2) := by
    rw [smul_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    ring
  have hYX : (c • X)^2*(c • Y) = (c^3) • (X^2*Y) := by
    rw [smul_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
  rw [ginibreAngularMixedCubic,hXY,hYX,← smul_sub,Matrix.trace_smul]
  rfl

theorem sum_im_ginibreAngularLogCubic_inverse (q β₀ β₁ : ℝ) (z : J → M) :
    let a := -β₀/β₁
    let c := (β₁*(1-a^L))⁻¹
    let p := (finRotate L).symm
    let X := ginibreCyclicLinearFilterInverse p β₀ β₁ L z
    (∑ i : J, (ginibreAngularLogCubic q (X (p i)) (X i)).im) =
      (c^3/54)*∑ i : J, ginibreCyclicAngularCubic a L z i := by
  intro a c p X
  have h := congrArg Complex.im (sum_ginibreAngularLogCubic_eq_mixed p q X)
  have h' : (∑ i : J, (ginibreAngularLogCubic q (X (p i)) (X i)).im) =
      (1/54:ℝ)*∑ i : J, (ginibreAngularMixedCubic (X (p i)) (X i)).re := by
    have hCoeff : (Complex.I/54 : ℂ) = (1/54:ℝ) • Complex.I := by norm_num [Complex.real_smul]; ring
    rw [hCoeff] at h
    rw [← Complex.imCLM_apply (∑ i : J, ginibreAngularLogCubic q (X (p i)) (X i)),map_sum,
      smul_mul_assoc,Complex.smul_im,Complex.I_mul_im,
      ← Complex.reCLM_apply (∑ i : J, ginibreAngularMixedCubic (X (p i)) (X i)),map_sum] at h
    simpa only [Complex.imCLM_apply,Complex.reCLM_apply,smul_eq_mul] using h
  rw [h']
  have hs (i : J) : (ginibreAngularMixedCubic (X (p i)) (X i)).re =
      c^3*ginibreCyclicAngularCubic a L z i := by
    change (ginibreAngularMixedCubic
      (c • ginibreCyclicGeometricSum p a L z (p i)) (c • ginibreCyclicGeometricSum p a L z i)).re = _
    rw [ginibreAngularMixedCubic_smul_smul,Complex.smul_re,smul_eq_mul]
    rfl
  simp_rw [hs,← Finset.mul_sum]
  ring

theorem memLp_and_integral_sq_ginibreScaledLinearAngularPhase_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z : Ω → J → M) (q β₀ β₁ : ℝ)
    {W v V D : ℝ} (hW : 0 < W) (hv : 0 ≤ v) (hD : 0 ≤ D)
    (hvV : v ≤ V/Real.sqrt W) :
    let a := -β₀/β₁
    let c := (β₁*(1-a^L))⁻¹
    let F (x : Ω) := ∑ i : J, ginibreCyclicAngularCubic a L (z x) i
    MemLp F 2 μ → (∫ x, (F x)^2 ∂μ) ≤ D*(L:ℝ)*v^6 →
    let p := (finRotate L).symm
    let X (x : Ω) := ginibreCyclicLinearFilterInverse p β₀ β₁ L (z x)
    let phase (x : Ω) := W*(∑ i : J, (ginibreAngularLogCubic q (X x (p i)) (X x i)).im)
    MemLp phase 2 μ ∧ (∫ x, (phase x)^2 ∂μ) ≤
      (c^3/54)^2*D*(L:ℝ)*(V^6/W) := by
  intro a c F hF hS p X phase
  let d := c^3/54
  have hEq (x : Ω) : phase x = (W*d)*F x := by
    change W*(∑ i : J, (ginibreAngularLogCubic q (X x (p i)) (X x i)).im) = _
    rw [sum_im_ginibreAngularLogCubic_inverse q β₀ β₁ (z x)]
    change W*(d*F x)=(W*d)*F x
    rw [mul_assoc]
  have hFn : phase = (W*d) • F := funext hEq
  refine ⟨hFn ▸ hF.const_smul (W*d),?_⟩
  calc
    _ = (W*d)^2*(∫ x, (F x)^2 ∂μ) := by
      simp only [hEq,mul_pow,integral_const_mul]
    _ ≤ (W*d)^2*(D*(L:ℝ)*v^6) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
    _ = (d^2*D*(L:ℝ))*(W^2*v^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ginibreCubicScaling_sq_le hW hv hvV) (by positivity)

end NHBandPoisson
