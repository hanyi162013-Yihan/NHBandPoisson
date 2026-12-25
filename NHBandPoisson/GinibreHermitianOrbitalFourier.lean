module

public import NHBandPoisson.GinibreGaussianFourierDeterminant
public import NHBandPoisson.GinibreAlternatingKernelComposition
public import NHBandPoisson.GinibreOrbitalComplexHCIZ

/-! The complex HCIZ expression against the squared Vandermonde and
independent real Gaussians evaluates to the Gaussian Fourier transform. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "γ" => (gaussianReal 0 1)
local notation "ω" => Measure.pi (fun _ : F ↦ γ)

def ginibreWeylGaussianMass (k : ℕ) : ℝ :=
  (k.factorial:ℝ)*∏ j : Fin k, (j.val.factorial:ℝ)

theorem ginibreWeylGaussianMass_pos (k : ℕ) : 0<ginibreWeylGaussianMass k := by
  unfold ginibreWeylGaussianMass
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem integral_ginibreVandermonde_mul_exp_det_gaussian (a : F → ℝ) :
    (∫ x : F → ℝ, (Matrix.vandermonde (fun i ↦ (x i:ℂ))).det*
      (ginibreOrbitalExpComplexMatrix (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ))).det ∂ω) =
        (k.factorial:ℂ)*(∏ i : F, (Real.exp (-(a i)^2/2):ℂ))*
          (Matrix.vandermonde (fun i ↦ Complex.I*(a i:ℂ))).det := by
  let f (j : F) (x : ℝ) := (x:ℂ)^j.val
  let g (j : F) (x : ℝ) := ginibreGaussianPhase (a j) x
  have h := integral_ginibreAlternatingKernel_comp γ f g
    (fun i j ↦ integrable_ginibreGaussianFourierMoment i.val (a j))
  have hG (x : F → ℝ) : (Matrix.of fun i j ↦ g j (x i)).det =
      (ginibreOrbitalExpComplexMatrix (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ))).det := by
    rw [← Matrix.det_transpose]
    apply congrArg Matrix.det
    ext i j
    rw [Matrix.transpose_apply,Matrix.of_apply,ginibreOrbitalExpComplexMatrix,Matrix.of_apply]
    change Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))=_
    rw [mul_comm]
  have hV (x : F → ℝ) : (Matrix.of fun i j ↦ f j (x i)).det =
      (Matrix.vandermonde (fun i ↦ (x i:ℂ))).det := rfl
  simp_rw [hV,hG] at h
  have hA : (Matrix.of fun i j ↦ ∫ y, f i y*g j y ∂γ) =
      (Matrix.of fun i (j : F) ↦ ginibreGaussianFourierMoment j.val (a i))ᵀ := rfl
  rw [hA,Matrix.det_transpose,det_ginibreGaussianFourierMoment,← mul_assoc] at h
  exact h

theorem integral_ginibreWeylGaussian_orbital_fourier_of_injective
    (a : F → ℝ) (ha : Function.Injective a) :
    (∫ x : F → ℝ, (Matrix.vandermonde (fun i ↦ (x i:ℂ))).det^2 *
      ginibreOrbitalComplexIntegral (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ)) ∂ω) =
    (ginibreWeylGaussianMass k:ℂ)*(∏ i : F, (Real.exp (-(a i)^2/2):ℂ)) := by
  let A (i : F) := Complex.I*(a i:ℂ)
  let V := (Matrix.vandermonde A).det
  let C : ℂ := ∏ j : F, (j.val.factorial:ℂ)
  have hA : Function.Injective A := fun i j h ↦ ha (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h))
  have hV : V≠0 := by
    unfold V
    rw [det_ginibreVandermonde_pairs]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ sub_ne_zero.mpr
      (fun h ↦ p.2.property.ne (hA h).symm)
  apply mul_right_cancel₀ hV
  rw [← integral_mul_const]
  have hP (x : F → ℝ) :
      ((Matrix.vandermonde (fun i ↦ (x i:ℂ))).det^2*
        ginibreOrbitalComplexIntegral A (fun i ↦ (x i:ℂ)))*V =
      C*((Matrix.vandermonde (fun i ↦ (x i:ℂ))).det*
        (ginibreOrbitalExpComplexMatrix A (fun i ↦ (x i:ℂ))).det) := by
    let X := (Matrix.vandermonde (fun i ↦ (x i:ℂ))).det
    calc
      _ = X*(ginibreOrbitalComplexIntegral A (fun i ↦ (x i:ℂ))*(V*X)) := by
        change X^2*ginibreOrbitalComplexIntegral A _*V=_
        ring
      _ = _ := by
        rw [ginibreOrbitalComplexHCIZ]
        change X*(C*(ginibreOrbitalExpComplexMatrix A _).det)=_
        ring
  change (∫ x : F → ℝ, ((Matrix.vandermonde (fun i ↦ (x i:ℂ))).det^2*
        ginibreOrbitalComplexIntegral A (fun i ↦ (x i:ℂ)))*V ∂ω)=_
  simp_rw [hP]
  rw [integral_const_mul,integral_ginibreVandermonde_mul_exp_det_gaussian]
  simp only [ginibreWeylGaussianMass,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_prod]
  change C*((k.factorial:ℂ)*(∏ i : F, (Real.exp (-(a i)^2/2):ℂ))*V)=_
  unfold C
  ring

end NHBandPoisson
