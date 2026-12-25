module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The remaining mass factor after extracting the path-edge minors. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem path_edgeSqrtMassProduct (n : ℕ) (μ : Fin (n+1) → ℝ) (hμ : ∀ i, 0 < μ i) :
    (∏ e : Fin n, Real.sqrt (μ e.castSucc * μ e.succ)) =
      (∏ k, μ k) / (Real.sqrt (μ 0) * Real.sqrt (μ (Fin.last n))) := by
  let r (i : Fin (n+1)) := Real.sqrt (μ i)
  let R := ∏ i, r i
  have h0 : 0 < r 0 := Real.sqrt_pos.mpr (hμ 0)
  have hn : 0 < r (Fin.last n) := Real.sqrt_pos.mpr (hμ _)
  have h₁ : (∏ e : Fin n, r e.castSucc) = R / r (Fin.last n) := by
    apply (eq_div_iff hn.ne').mpr
    exact (Fin.prod_univ_castSucc r).symm
  have h₂ : (∏ e : Fin n, r e.succ) = R / r 0 := by
    apply (eq_div_iff h0.ne').mpr
    rw [mul_comm]
    exact (Fin.prod_univ_succ r).symm
  have h₃ : (∏ k, μ k) = R * R := by
    unfold R
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (Real.mul_self_sqrt (hμ k).le).symm
  have he (e : Fin n) : Real.sqrt (μ e.castSucc * μ e.succ) = r e.castSucc * r e.succ :=
    Real.sqrt_mul (hμ _).le _
  simp_rw [he]
  rw [Finset.prod_mul_distrib, h₁, h₂, h₃, div_mul_div_comm, mul_comm (r (Fin.last n)) (r 0)]

/-- The path mass factor in (D.2) is the endpoint ratio times the tilt by
half the total log increment. -/
theorem kernelPathMassFactor_eq_endpointTilt (n : ℕ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ i, 0 < μ i) (Slast : ℝ) :
    Slast / (∏ k, μ k) * (∏ e : Fin n, Real.sqrt (μ e.castSucc * μ e.succ)) =
      Real.exp (Real.log (μ (Fin.last n) / μ 0) / 2) * (Slast / μ (Fin.last n)) := by
  let a := μ 0
  let b := μ (Fin.last n)
  have ha : 0 < a := hμ 0
  have hb : 0 < b := hμ _
  have hp : (∏ k, μ k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hμ k).ne'
  have hra : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hrb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have he : Real.exp (Real.log (b/a) / 2) = Real.sqrt (b/a) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hb ha)]
    congr 1
    ring
  rw [path_edgeSqrtMassProduct n μ hμ]
  change Slast / (∏ k, μ k) * ((∏ k, μ k) / (Real.sqrt a * Real.sqrt b)) = _
  rw [show Real.exp (Real.log (μ (Fin.last n) / μ 0)/2) = Real.sqrt (b/a) from he,
    Real.sqrt_div hb.le]
  change Slast / (∏ k, μ k) * ((∏ k, μ k) / (Real.sqrt a * Real.sqrt b)) =
    (Real.sqrt b / Real.sqrt a) * (Slast / b)
  calc
    _ = Slast / (Real.sqrt a * Real.sqrt b) := by field_simp [hp, hra, hrb]
    _ = (Slast / Real.sqrt a) * (Real.sqrt b)⁻¹ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv (Slast / Real.sqrt a)]
    _ = (Slast / Real.sqrt a) * (Real.sqrt b / b) := by rw [Real.sqrt_div_self]
    _ = _ := by ring

end NHBandPoisson
