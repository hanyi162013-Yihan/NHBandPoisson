module

public import NHBandPoisson.RealShapeGammaMoments

/-! The third and fourth central moments of a gamma law follow
from its integer-moment recurrence for arbitrary real shapes. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem integral_realShapeGamma_centered_cube_and_fourth {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    let μ := gammaMeasure a θ⁻¹
    let m := a*θ
    (∫ x, (x-m)^3 ∂μ) = 2*a*θ^3 ∧
      (∫ x, (x-m)^4 ∂μ) = (3*a^2+6*a)*θ^4 := by
  intro μ m
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hθ)
  obtain ⟨h₁,h₂,h₃⟩ := integral_realShapeGamma_one_two_three ha hθ
  have h₄ : (∫ x, x^4 ∂μ) = a*(a+1)*(a+2)*(a+3)*θ^4 := by
    have h := integral_realShapeGamma_pow_succ ha (inv_pos.mpr hθ) 3
    change (∫ x, x^4 ∂μ) = ((a+((3:ℕ):ℝ))/θ⁻¹)*(∫ x, x^3 ∂μ) at h
    rw [Nat.cast_ofNat,h₃] at h
    rw [h]
    simp only [div_eq_mul_inv,inv_inv]
    ring
  have hI (k : ℕ) : Integrable (fun x : ℝ ↦ x^k) μ := integrable_realShapeGamma_pow ha (inv_pos.mpr hθ) k
  have hX : Integrable (fun x : ℝ ↦ x) μ := by simpa only [pow_one] using hI 1
  constructor
  · have he (x : ℝ) : (x-m)^3 = x^3 - 3*m*x^2 + 3*m^2*x - m^3 := by ring
    have hA := (hI 3).sub ((hI 2).const_mul (3*m))
    have hB := hA.add (hX.const_mul (3*m^2))
    have hn₁ := integral_sub (hI 3) ((hI 2).const_mul (3*m))
    have hn₂ := integral_add hA (hX.const_mul (3*m^2))
    have hn₃ := integral_sub hB (integrable_const (m^3))
    simp only [Pi.add_apply,Pi.sub_apply] at hn₁ hn₂ hn₃
    simp_rw [he]
    rw [hn₃, hn₂, hn₁, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul, h₃,h₂,h₁]
    unfold m
    ring
  · have he (x : ℝ) : (x-m)^4 = x^4 - 4*m*x^3 + 6*m^2*x^2 - 4*m^3*x + m^4 := by ring
    have hA := (hI 4).sub ((hI 3).const_mul (4*m))
    have hB := hA.add ((hI 2).const_mul (6*m^2))
    have hC := hB.sub (hX.const_mul (4*m^3))
    have hn₁ := integral_sub (hI 4) ((hI 3).const_mul (4*m))
    have hn₂ := integral_add hA ((hI 2).const_mul (6*m^2))
    have hn₃ := integral_sub hB (hX.const_mul (4*m^3))
    have hn₄ := integral_add hC (integrable_const (m^4))
    simp only [Pi.add_apply,Pi.sub_apply] at hn₁ hn₂ hn₃ hn₄
    simp_rw [he]
    rw [hn₄,hn₃,hn₂,hn₁,integral_const_mul,integral_const_mul,integral_const_mul,integral_const,
      probReal_univ,one_smul,h₄,h₃,h₂,h₁]
    unfold m
    ring

end NHBandPoisson
