module

public import NHBandPoisson.GinibreSchurSourceEnvelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The geometric squared radius provides the exact determinant input
to the outside-chart Schur bound, with uniform microscopic control
even when the base point is zero. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}

def ginibreSchurGeometricSquaredRadius (z : Fin k → ℂ) : ℝ :=
  Complex.normSq (∏ i, z i)^((k:ℝ)⁻¹)

theorem ginibreSchurGeometricSquaredRadius_nonneg (z : Fin k → ℂ) :
    0≤ginibreSchurGeometricSquaredRadius z :=
  Real.rpow_nonneg (Complex.normSq_nonneg _) _

theorem ginibreSchurGeometricSquaredRadius_pow (hk : 0<k) (z : Fin k → ℂ) :
    (ginibreSchurGeometricSquaredRadius z)^k=Complex.normSq (∏ i, z i) := by
  have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  unfold ginibreSchurGeometricSquaredRadius
  rw [← Real.rpow_mul_natCast (Complex.normSq_nonneg _),inv_mul_cancel₀ hk',Real.rpow_one]

theorem ginibreSchurGeometricSquaredRadius_bounds (hk : 0<k)
    (z : Fin k → ℂ) {m M : ℝ} (hm : 0≤m) (hM : 0≤M)
    (h : ∀ i, m≤‖z i‖^2 ∧ ‖z i‖^2≤M) :
    m≤ginibreSchurGeometricSquaredRadius z ∧ ginibreSchurGeometricSquaredRadius z≤M := by
  have hq := ginibreSchurGeometricSquaredRadius_nonneg z
  have hprod : Complex.normSq (∏ i, z i)=∏ i, ‖z i‖^2 := by
    simp only [Complex.normSq_eq_norm_sq,norm_prod,Finset.prod_pow]
  have hConst (b : ℝ) : (∏ _ : Fin k, b)=b^k := by simp
  constructor
  · apply (pow_le_pow_iff_left₀ hm hq hk.ne').mp
    rw [ginibreSchurGeometricSquaredRadius_pow hk,hprod,← hConst m]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hm) (fun i _ ↦ (h i).1)
  · apply (pow_le_pow_iff_left₀ hq hM hk.ne').mp
    rw [ginibreSchurGeometricSquaredRadius_pow hk,hprod,← hConst M]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ (h i).2)

theorem abs_ginibreSchurGeometricSquaredRadius_sub_le
    (hk : 0<k) (z : Fin k → ℂ) (a : ℂ) {ρ : ℝ}
    (hρ : 0≤ρ) (hz : ∀ i, ‖z i-a‖≤ρ) :
    |ginibreSchurGeometricSquaredRadius z-‖a‖^2|≤ρ*(2*‖a‖+ρ) := by
  let e := ρ*(2*‖a‖+ρ)
  have he : 0≤e := by unfold e; positivity
  have h₀ (i : Fin k) : |‖z i‖-‖a‖|≤ρ := (abs_norm_sub_norm_le _ _).trans (hz i)
  have h₁ (i : Fin k) : ‖z i‖+‖a‖≤2*‖a‖+ρ := by
    have h := (le_abs_self (‖z i‖-‖a‖)).trans (h₀ i)
    linarith only [h]
  have h₂ (i : Fin k) : |‖z i‖^2-‖a‖^2|≤e := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0≤‖z i‖+‖a‖)]
    exact (mul_le_mul (h₁ i) (h₀ i) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  obtain ⟨hlo,hhi⟩ := ginibreSchurGeometricSquaredRadius_bounds hk z
    (m:=max 0 (‖a‖^2-e)) (M:=‖a‖^2+e)
    (show 0≤max 0 (‖a‖^2-e) from le_max_left _ _) (add_nonneg (sq_nonneg _) he) (fun i ↦ by
      obtain ⟨h₃,h₄⟩ := abs_le.mp (h₂ i)
      exact ⟨max_le (sq_nonneg _) (by linarith only [h₃]),by linarith only [h₄]⟩)
  change |ginibreSchurGeometricSquaredRadius z-‖a‖^2|≤e
  apply abs_le.mpr
  exact ⟨by linarith only [(le_max_right 0 (‖a‖^2-e)).trans hlo],by linarith only [hhi]⟩

end NHBandPoisson
