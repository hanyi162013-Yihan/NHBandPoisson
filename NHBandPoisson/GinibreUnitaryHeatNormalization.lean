module

public import NHBandPoisson.GinibreUnitarySpectralHeat

/-! The trivial Weyl mode gives the exact Haar mass. Positive spectral
coefficients give the peak at the identity. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "U" => ComplexUnitary F
local notation "H" => complexUnitaryHaar F
local notation "W" => GinibreWeylMode k

def ginibreWeylTrivialMode (k : ℕ) : GinibreWeylMode k :=
  ⟨fun i ↦ (i.val:ℤ),fun i j h ↦ by
    change (i.val:ℤ)<(j.val:ℤ)
    exact_mod_cast (show i.val<j.val from h)⟩

theorem ginibreUnitaryWeylCharacter_trivial (u : U) :
    ginibreUnitaryWeylCharacter 0 (fun i : F ↦ i.val) u = 1 := by
  let p := u.val.charpoly
  have hp : p.Monic := Matrix.charpoly_monic _
  have hDegree : p.degree=(k:WithBot ℕ) := by
    rw [degree_eq_natDegree hp.ne_zero,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hM : ginibreWeylRemainderMatrix p (fun i : F ↦ i.val)=(1:Matrix F F ℂ) := by
    ext i j
    change ((X^j.val:ℂ[X]) %ₘ p).coeff i.val = (1:Matrix F F ℂ) i j
    have hlt : (X^j.val:ℂ[X]).degree<p.degree := by
      rw [hDegree,degree_X_pow]
      exact_mod_cast j.isLt
    rw [(modByMonic_eq_self_iff hp).mpr hlt,coeff_X_pow,Matrix.one_apply]
    by_cases h : i=j
    · subst j; simp
    · have he : i.val≠j.val := fun he ↦ h (Fin.ext he)
      simp [h,he]
  unfold ginibreUnitaryWeylCharacter
  change u.val.det^((0:ℤ))*(ginibreWeylRemainderMatrix p (fun i : F ↦ i.val)).det=1
  rw [zpow_zero,hM,Matrix.det_one,one_mul]

theorem integral_ginibreWeylModeCharacter (a : W) :
    (∫ u : U, ginibreWeylModeCharacter a u ∂H) = if a=ginibreWeylTrivialMode k then 1 else 0 := by
  have h := integral_ginibreUnitaryWeylCharacter_pair 0 (ginibreWeylModeShift a)
    (fun i : F ↦ i.val) (ginibreWeylModeNat a)
  simp only [ginibreUnitaryWeylCharacter_trivial,map_one,one_mul,zero_add,
    ginibreWeylMode_shift_add_nat] at h
  change (∫ u : U, ginibreWeylModeCharacter a u ∂H) = _ at h
  exact h.trans (det_ginibreWeylModeFrequencyMatch a (ginibreWeylTrivialMode k))

theorem ginibreWeylTrivialMode_dimension (k : ℕ) :
    ginibreWeylModeDimension (ginibreWeylTrivialMode k) = 1 := by
  apply Complex.ofReal_injective
  have h := ginibreUnitaryWeylCharacter_one_eq_vandermonde 0 (fun i : Fin k ↦ i.val)
  rw [ginibreUnitaryWeylCharacter_trivial,Matrix.det_vandermonde] at h
  unfold ginibreWeylModeDimension ginibreWeylTrivialMode
  push_cast
  exact h.symm

theorem ginibreWeylTrivialMode_energy (k : ℕ) :
    ginibreWeylModeEnergy (ginibreWeylTrivialMode k)=0 := by
  simp [ginibreWeylModeEnergy,ginibreWeylTrivialMode,ginibreWeylZeroEnergy]

theorem integral_ginibreUnitarySpectralHeat (t : ℝ) (ht : 0<t) :
    (∫ u : U, ginibreUnitarySpectralHeat k t u ∂H)=1 := by
  let L : C(U,ℂ) →L[ℂ] ℂ := ginibreUnitaryHaarIntegrate
  change L (∑' a : W, ginibreWeylHeatTerm t a)=1
  rw [L.map_tsum (summable_norm_ginibreWeylHeatTerm t ht).of_norm]
  change (∑' a : W, ∫ u : U, ginibreWeylHeatCoefficient t a * ginibreWeylModeCharacter a u ∂H)=1
  simp_rw [integral_const_mul,integral_ginibreWeylModeCharacter]
  rw [tsum_eq_single (ginibreWeylTrivialMode k)]
  · simp [ginibreWeylHeatCoefficient,ginibreWeylTrivialMode_dimension,ginibreWeylTrivialMode_energy]
  · intro a ha
    rw [ite_eq_right ha,mul_zero]

theorem ginibreUnitarySpectralHeat_conj (t : ℝ) (ht : 0<t) (u v : U) :
    ginibreUnitarySpectralHeat k t (u*v*u⁻¹) = ginibreUnitarySpectralHeat k t v := by
  rw [ginibreUnitarySpectralHeat_apply _ ht,ginibreUnitarySpectralHeat_apply _ ht]
  simp_rw [ginibreWeylModeCharacter,ginibreUnitaryWeylCharacter_conj]

def ginibreUnitarySpectralHeatPeak (k : ℕ) (t : ℝ) : ℝ :=
  ∑' a : GinibreWeylMode k,
    ginibreWeylModeDimension a ^ 2 * Real.exp (-t*ginibreWeylModeEnergy a)

theorem ginibreUnitarySpectralHeat_one (t : ℝ) (ht : 0<t) :
    ginibreUnitarySpectralHeat k t (1 : U) = (ginibreUnitarySpectralHeatPeak k t:ℂ) := by
  rw [ginibreUnitarySpectralHeat_apply _ ht,ginibreUnitarySpectralHeatPeak,Complex.ofReal_tsum]
  apply tsum_congr
  intro a
  rw [ginibreWeylHeatCoefficient,ginibreWeylModeCharacter_one,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem ginibreUnitarySpectralHeatPeak_pos (k : ℕ) (t : ℝ) (ht : 0<t) :
    0<ginibreUnitarySpectralHeatPeak k t := by
  unfold ginibreUnitarySpectralHeatPeak
  have hs := summable_ginibreWeylModeDimension_sq_mul_heat k t ht
  have h := hs.le_tsum (ginibreWeylTrivialMode k) (fun _ _ ↦ by positivity)
  rw [ginibreWeylTrivialMode_dimension,ginibreWeylTrivialMode_energy,one_pow,mul_zero,
    Real.exp_zero,mul_one] at h
  exact zero_lt_one.trans_le h

theorem norm_ginibreUnitarySpectralHeat_le_peak (t : ℝ) (ht : 0<t) (u : U) :
    ‖ginibreUnitarySpectralHeat k t u‖ ≤ ginibreUnitarySpectralHeatPeak k t := by
  let f (a : W) := ginibreWeylHeatTerm t a u
  have h (a : W) : ‖f a‖ ≤ ginibreWeylModeDimension a ^ 2 *
      Real.exp (-t*ginibreWeylModeEnergy a) :=
    ((ginibreWeylHeatTerm t a).norm_coe_le_norm u).trans (norm_ginibreWeylHeatTerm_le t a)
  have hS := summable_ginibreWeylModeDimension_sq_mul_heat k t ht
  have hf : Summable (fun a ↦ ‖f a‖) := hS.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h
  rw [ginibreUnitarySpectralHeat_apply _ ht]
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum h hS)

end NHBandPoisson
