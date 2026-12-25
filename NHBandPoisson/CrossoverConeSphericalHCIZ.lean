module

public import NHBandPoisson.CrossoverConeSphericalOrbitalFormula
public import NHBandPoisson.CrossoverConeReciprocalWeylTilt

/-! At the Weyl shift the spherical transform is the additive
Harish-Chandra integral times the reciprocal Weyl density factor. -/

public noncomputable section

open Function Matrix MeasureTheory Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ

theorem crossoverConePrincipalOrbitalIntegral_eq_hermitianOrbitalIntegral {k : ℕ}
    (a s : V[k]) :
    crossoverConePrincipalOrbitalIntegral a s =
      ∫ u : U[k], crossoverConePrincipalPower s (ginibreHermitianOrbitalMatrix a u)
        ∂complexUnitaryHaar (Fin k) := by
  let f (u : U[k]) := crossoverConePrincipalPower s (ginibreHermitianOrbitalMatrix a u)
  have hM : Measurable f := (measurable_crossoverConePrincipalPower s).comp
    (continuous_ginibreHermitianOrbitalMatrix.comp (continuous_const.prodMk continuous_id)).measurable
  have h := measurePreserving_inv_complexUnitaryHaar (I := Fin k)
  have hInt := integral_map (μ := complexUnitaryHaar (Fin k)) h.measurable.aemeasurable hM.aestronglyMeasurable
  rw [h.map_eq] at hInt
  change _ = ∫ u, f u ∂complexUnitaryHaar (Fin k)
  rw [hInt]
  unfold crossoverConePrincipalOrbitalIntegral
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ congrArg (crossoverConePrincipalPower s) ?_
  unfold crossoverConePrincipalOrbitalMatrix ginibreHermitianOrbitalMatrix
  rw [Unitary.conjStarAlgAut_apply]
  change u.valᴴ * Matrix.diagonal (fun i ↦ (a i:ℂ)) * u.val =
    u.valᴴ * Matrix.diagonal (fun i ↦ (a i:ℂ)) * (u.valᴴ)ᴴ
  rw [Matrix.conjTranspose_conjTranspose]

theorem crossoverConePrincipalOrbitalIntegral_eq_hciz {k : ℕ} (x z : V[k+1])
    (hx : StrictMono x) (hz : StrictMono z) :
    crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x) (fun i ↦ z i-((k:ℝ)/2-i.val)) =
      (crossoverConeWeylRatio x)⁻¹ * ginibreOrbitalRealIntegral x z := by
  let c := ginibreWeylFrequencyCenter (k+1)
  let b (i : Fin (k+1)) := z i + c
  let a := Real.exp ∘ x
  have hb : StrictMono b := fun i j hij ↦ add_lt_add_left (hz hij) c
  have ha : StrictMono a := Real.exp_strictMono.comp hx
  have hc : c = (k:ℝ)/2 := by
    simp [c,ginibreWeylFrequencyCenter,Nat.cast_add]
  have hs : crossoverConePrincipalPowerExponents b = (fun i ↦ z i-((k:ℝ)/2-i.val)) := by
    funext i
    unfold crossoverConePrincipalPowerExponents b
    rw [hc,Nat.cast_add,Nat.cast_one]
    ring
  rw [← hs,crossoverConePrincipalOrbitalIntegral_eq_det _ a b ha (fun _ ↦ Real.exp_pos _) hb,
    ginibreOrbitalRealIntegral_eq_det _ x z hx hz]
  have hLog : Real.log ∘ a = x := by funext i; exact Real.log_exp _
  have hDet : (ginibreOrbitalExpMatrix x b).det =
      Real.exp (c*∑ i, x i)*(ginibreOrbitalExpMatrix x z).det := by
    have h : ginibreOrbitalExpMatrix x b =
        Matrix.diagonal (fun i ↦ Real.exp (c*x i))*ginibreOrbitalExpMatrix x z := by
      ext i j
      rw [Matrix.diagonal_mul]
      change Real.exp ((z j+c)*x i) = Real.exp (c*x i)*Real.exp (z j*x i)
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h,Matrix.det_mul,Matrix.det_diagonal,← Real.exp_sum,← Finset.mul_sum]
  have hV : (Matrix.vandermonde b).det = (Matrix.vandermonde z).det := Matrix.det_vandermonde_add z c
  have hA : (Matrix.vandermonde a).det =
      Real.exp (c*∑ i, x i)*((Matrix.vandermonde x).det*crossoverConeWeylRatio x) := by
    have hW := (crossoverConeWeylDenominator_eq_vandermonde x).symm
    rw [crossoverConeWeylDenominator_eq_vandermonde_mul_ratio,neg_mul,Real.exp_neg] at hW
    change (Real.exp (c*∑ i, x i))⁻¹ * (Matrix.vandermonde a).det =
      (Matrix.vandermonde x).det*crossoverConeWeylRatio x at hW
    rw [← hW,← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]
  rw [hLog,hDet,hV,hA]
  field_simp [Real.exp_ne_zero _,(ginibreVandermonde_det_pos x hx).ne',
    (ginibreVandermonde_det_pos z hz).ne',(crossoverConeWeylRatio_pos x).ne']

end NHBandPoisson
