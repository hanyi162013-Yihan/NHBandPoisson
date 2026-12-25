module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The gain from the common translation at tilt exponent three quarters. -/

@[expose] public section

namespace NHBandPoisson

/-- The prefactor drift exceeds the quadratic energy cost by a positive
multiple of the number of increments divided by the width. -/
theorem kernelTransmission_shiftGain {W N h S V₀ V₁ P₀ P₁ E C H : ℝ}
    (hW : 1≤W) (hN : 0≤N) (hh : 0≤h) (hE : 0≤E) (hC : 0≤C)
    (hLow : 1≤W*h) (hHigh : W*h≤H)
    (hEnergy : W*(V₁-V₀) ≤ (3/4)*S+(3/8)*N*h+E*(W*h)+(N/32)*h)
    (hPrefactor : (N/2)*h-(N/32+C)*h≤P₁-P₀) :
    N/(16*W)-(E+C)*H ≤ (-W*V₁+P₁)-(-W*V₀+P₀-(3/4)*S) := by
  have hW' : 0<W := zero_lt_one.trans_le hW
  have hL : N/(16*W) ≤ (N/16)*h := by
    rw [← div_div,div_le_iff₀ hW']
    calc
      N/16 = (N/16)*1 := (mul_one _).symm
      _ ≤ (N/16)*(W*h) := mul_le_mul_of_nonneg_left hLow (by positivity)
      _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_left hHigh hE
  have h₂ := mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left hh hW).trans hHigh) hC
  linarith only [hL,h₁,h₂,hEnergy,hPrefactor]

theorem kernelTransmission_energy_scaledUpper {W N a h S V₀ V₁ E R : ℝ}
    (hW : 0<W) (hN : 0≤N) (hh : 0≤h) (hMain : W*a*h=3/4)
    (hR : W*R≤1/32)
    (hEnergy : |V₁-V₀-a*(S*h+N*h^2/2)|≤(E+N*R)*h) :
    W*(V₁-V₀)≤(3/4)*S+(3/8)*N*h+E*(W*h)+(N/32)*h := by
  have hLin : W*(a*(S*h+N*h^2/2))=(3/4)*S+(3/8)*N*h := by
    calc
      _ = (W*a*h)*(S+N*h/2) := by ring
      _ = _ := by rw [hMain]; ring
  have hCub := mul_le_mul_of_nonneg_left hR (mul_nonneg hN hh)
  have hUp : W*(V₁-V₀-a*(S*h+N*h^2/2)) ≤ W*((E+N*R)*h) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hEnergy) hW.le
  linarith only [hLin,hCub,hUp]

end NHBandPoisson
