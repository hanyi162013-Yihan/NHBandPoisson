module

public import NHBandPoisson.GinibreHeatLocalPositive
public import NHBandPoisson.GinibreUnitaryWeylModes

/-! Inversion conjugates every spectral character and therefore
preserves the real heat kernel. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k : ℕ}
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreUnitarySpectralHeat_inv (t : ℝ) (ht : 0<t) (u : U) :
    ginibreUnitarySpectralHeat k t u⁻¹ = ginibreUnitarySpectralHeat k t u := by
  have h : star (ginibreUnitarySpectralHeat k t u) = ginibreUnitarySpectralHeat k t u := by
    rw [← ofReal_ginibreUnitaryHeatReal k t ht u]
    exact Complex.conj_ofReal _
  apply Eq.trans _ h
  rw [ginibreUnitarySpectralHeat_apply _ ht,ginibreUnitarySpectralHeat_apply _ ht,tsum_star]
  apply tsum_congr
  intro a
  rw [ginibreWeylModeCharacter_inv,star_mul,mul_comm (star (ginibreWeylModeCharacter a u))]
  congr 1
  symm
  exact Complex.conj_ofReal _

end NHBandPoisson
