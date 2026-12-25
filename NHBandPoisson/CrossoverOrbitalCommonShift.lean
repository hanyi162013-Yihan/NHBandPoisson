module

public import NHBandPoisson.GinibreOrbitalRealIntegral

/-! Adding scalars to both logarithmic spectra contributes only
their traces to the real orbital exponential. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem crossoverDiagonal_add_scalar (a : I→ℂ) (c : ℂ) :
    Matrix.diagonal (fun i ↦ a i+c)=Matrix.diagonal a+c • (1:Matrix I I ℂ) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.smul_apply]
  · simp [Matrix.smul_apply,h]

theorem ginibrePairedOrbitalExponent_commonShift (a x : I→ℂ) (c d : ℂ) (u : ComplexUnitary I) :
    ginibrePairedOrbitalExponent (fun i ↦ a i+c) (fun i ↦ x i+d) u=
      ginibrePairedOrbitalExponent a x u+c*(∑ i,x i)+d*(∑ i,a i)+(Fintype.card I:ℂ)*c*d := by
  let A := Matrix.diagonal a
  let X := Matrix.diagonal x
  let V := u.val
  have hT : (Vᴴ*A*V).trace=∑ i,a i := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,show V*Vᴴ=1 from complexUnitary_mul_conjTranspose u,
      Matrix.one_mul,Matrix.trace_diagonal]
  have hC : Vᴴ*(A+c • 1)*V=Vᴴ*A*V+c • 1 := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show Vᴴ*V=1 from complexUnitary_conjTranspose_mul u]
  unfold ginibrePairedOrbitalExponent
  rw [crossoverDiagonal_add_scalar,crossoverDiagonal_add_scalar]
  change (Vᴴ*(A+c • 1)*V*(X+d • 1)).trace=_
  rw [hC]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Matrix.trace_diagonal,smul_eq_mul,hT,X]
  dsimp only [V,A,X]
  ring

theorem ginibreOrbitalRealIntegral_commonShift (a x : I→ℝ) (c d : ℝ) :
    ginibreOrbitalRealIntegral (fun i ↦ a i+c) (fun i ↦ x i+d)=
      Real.exp (c*(∑ i,x i)+d*(∑ i,a i)+(Fintype.card I:ℝ)*c*d)*
        ginibreOrbitalRealIntegral a x := by
  let z := c*(∑ i,x i)+d*(∑ i,a i)+(Fintype.card I:ℝ)*c*d
  unfold ginibreOrbitalRealIntegral
  change _=Real.exp z*_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold ginibreOrbitalRealWeight
  simp only [Complex.ofReal_add,ginibrePairedOrbitalExponent_commonShift,Complex.add_re,
    ← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [← Real.exp_add]
  congr 1
  unfold z
  ring

end NHBandPoisson
