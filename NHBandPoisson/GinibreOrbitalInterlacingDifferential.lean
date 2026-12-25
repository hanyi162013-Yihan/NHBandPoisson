module

public import NHBandPoisson.GinibreOrbitalInterlacingRoots
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The derivative of the principal-corner residue map in simplex coordinates. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)
local notation "I" => Fin (n+1)

def ginibreInterlaceChart (a : I → ℝ) (b : V) : V :=
  fun i ↦ ginibreInterlaceWeight a b i.castSucc

def ginibreInterlaceChartDifferential (a : I → ℝ) (b : V) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i : Fin n ↦
    (∏ r ∈ Finset.univ.erase i.castSucc, (a i.castSucc-a r))⁻¹ •
      ∑ j : Fin n, (∏ l ∈ Finset.univ.erase j, (a i.castSucc-b l)) •
        -(ContinuousLinearMap.proj j : V →L[ℝ] ℝ)

theorem hasFDerivAt_ginibreInterlaceChart (a : I → ℝ) (b : V) :
    HasFDerivAt (ginibreInterlaceChart a) (ginibreInterlaceChartDifferential a b) b := by
  unfold ginibreInterlaceChart ginibreInterlaceChartDifferential
  apply hasFDerivAt_pi.mpr
  intro i
  let z := a i.castSucc
  have h (j : Fin n) : HasFDerivAt (fun x : V ↦ z-x j) (-(ContinuousLinearMap.proj j : V →L[ℝ] ℝ)) b := by
    have hBase := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt (x:=b)
    simpa only [sub_eq_add_neg,ContinuousLinearMap.proj_apply,Pi.neg_apply] using hBase.neg.const_add z
  have hp := HasFDerivAt.finsetProd (u:=Finset.univ) (fun j _ ↦ h j)
  simpa [ginibreInterlaceWeight,z,div_eq_inv_mul] using
    hp.const_mul (∏ r ∈ Finset.univ.erase i.castSucc, (z-a r))⁻¹

theorem toMatrix_ginibreInterlaceChartDifferential_apply (a : I → ℝ) (b : V)
    (i j : Fin n) (h : a i.castSucc ≠ b j) :
    (LinearMap.toMatrix' (ginibreInterlaceChartDifferential a b).toLinearMap) i j =
      -ginibreInterlaceChart a b i*(a i.castSucc-b j)⁻¹ := by
  rw [LinearMap.toMatrix'_apply]
  change ginibreInterlaceChartDifferential a b (Pi.single j 1) i = _
  simp only [ginibreInterlaceChartDifferential,ContinuousLinearMap.pi_apply,smul_apply,
    sum_apply,neg_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
    unfold ginibreInterlaceChart ginibreInterlaceWeight
    rw [← Finset.prod_erase_mul _ (fun l ↦ a i.castSucc-b l) (Finset.mem_univ j)]
    have h₁ := sub_ne_zero.mpr h
    rw [div_eq_inv_mul]
    let d := (∏ r ∈ Finset.univ.erase i.castSucc, (a i.castSucc-a r))⁻¹
    let q := ∏ l ∈ Finset.univ.erase j, (a i.castSucc-b l)
    let t := a i.castSucc-b j
    change d*(q * -1) = -(d*(q*t))*t⁻¹
    calc
      _ = -(d*q) * (t*t⁻¹) := by rw [mul_inv_cancel₀ h₁,mul_one]; ring
      _ = _ := by ring
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,neg_zero,mul_zero]
  · simp

end NHBandPoisson
