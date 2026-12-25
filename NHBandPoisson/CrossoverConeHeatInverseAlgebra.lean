module

public import NHBandPoisson.CrossoverConeHeatDensityBound
public import NHBandPoisson.GinibreHaarSpectralPath

/-! Inversion negates the log spectrum in an orbital representation.
The analytic radial heat profile from the identity is even. -/

public noncomputable section

open Function Matrix Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)

theorem crossoverNormalizedSinh_neg (x : ℝ) :
    crossoverNormalizedSinh (-x) = crossoverNormalizedSinh x := by
  by_cases hx : x=0
  · subst x
    simp
  · have h := mul_crossoverNormalizedSinh (-x)
    rw [neg_div,Real.sinh_neg,mul_neg,neg_mul] at h
    exact mul_left_cancel₀ hx ((neg_inj.mp h).trans (mul_crossoverNormalizedSinh x).symm)

theorem crossoverConeWeylRatio_neg {k : ℕ} (x : V[k]) :
    crossoverConeWeylRatio (-x) = crossoverConeWeylRatio x := by
  unfold crossoverConeWeylRatio
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  change crossoverNormalizedSinh (-x j - -x i) = crossoverNormalizedSinh (x j - x i)
  rw [show -x j - -x i = -(x j-x i) by ring,crossoverNormalizedSinh_neg]

theorem crossoverConeContinuousRadialHeatKernel_identity_neg {k : ℕ} (T : ℝ) (x : V[k]) :
    crossoverConeContinuousRadialHeatKernel T 0 (-x) = crossoverConeContinuousRadialHeatKernel T 0 x := by
  rw [crossoverConeContinuousRadialHeatKernel_identity_factor T (-x),
    crossoverConeContinuousRadialHeatKernel_identity_factor T x,crossoverConeWeylRatio_neg]
  simp only [Pi.neg_apply,neg_sq]

theorem inv_crossoverConeOrbitalReadout {k : ℕ} (x : V[k]) (u : U[k]) :
    (crossoverConeOrbitalReadout k (x,u))⁻¹ = crossoverConeOrbitalReadout k (-x,u) := by
  let D (y : V[k]) : M[k] := Matrix.diagonal (fun i ↦ (Real.exp (y i):ℂ))
  have hD : (D x)⁻¹ = D (-x) := by
    apply Matrix.inv_eq_left_inv
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin k ↦ (Real.exp ((-x) i):ℂ)*(Real.exp (x i):ℂ)) = 1 := by
      ext i
      simp only [Pi.neg_apply,Pi.one_apply,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,
        Complex.ofReal_one]
    rw [h]
    exact Matrix.diagonal_one
  have hL : u.val⁻¹ = u.valᴴ := Matrix.inv_eq_left_inv (complexUnitary_conjTranspose_mul u)
  have hR : (u.valᴴ)⁻¹ = u.val := Matrix.inv_eq_left_inv (complexUnitary_mul_conjTranspose u)
  unfold crossoverConeOrbitalReadout ginibreHermitianOrbitalMatrix
  simp only [Unitary.conjStarAlgAut_apply]
  change ((u.val*D x)*u.valᴴ)⁻¹ = (u.val*D (-x))*u.valᴴ
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,hL,hR,hD,Matrix.mul_assoc]

theorem exists_crossoverConeOrbitalReadout_posDef {k : ℕ} (P : P[k]) :
    ∃ x : V[k], ∃ u : U[k], crossoverConeOrbitalReadout k (x,u) = P.val := by
  obtain ⟨u,x,hu⟩ := exists_ginibreHaarSpectralPath_one P.val P.property
  refine ⟨x,u,?_⟩
  rw [← hu,ginibreHaarSpectralPath_eq_mul,crossoverConeOrbitalReadout,ginibreHermitianOrbitalMatrix,
    Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  simp only [one_mul,Complex.ofReal_exp]

theorem charpoly_crossoverConeInverseFactorCongruence_one (k : ℕ) (P : P[k+1]) :
    (crossoverConeFactorCongruence (crossoverPositiveConeCholeskyFactor k P)⁻¹ 1).charpoly =
      P.val⁻¹.charpoly := by
  let A := crossoverPositiveConeCholeskyFactor k P
  change ((A⁻¹*1)*(A⁻¹)ᴴ).charpoly = (P.val⁻¹).charpoly
  rw [mul_one,Matrix.charpoly_mul_comm,Matrix.conjTranspose_nonsing_inv,← Matrix.mul_inv_rev,
    crossoverPositiveConeCholeskyFactor_gram k P]

end NHBandPoisson
