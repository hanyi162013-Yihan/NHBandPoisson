module

public import NHBandPoisson.GinibreFlatCompactAsymptotic
public import NHBandPoisson.GinibreDenseCoareaConstant
public import NHBandPoisson.CrossoverPathFunctional

/-! Constants in Definition 1.9. The triangular index type has b complex
coordinates, and the exponent of 2π in the unitary volume is k(k+1)/2. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def definition19VolumeConstant (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (j.factorial:ℝ)) / (2*Real.pi)^(k*(k+1)/2)

theorem definition19_strict_entries (k : ℕ) :
    Fintype.card (FlagLowerEntry k) = k*(k-1)/2 := by
  rw [card_ginibreFlagLowerEntry]
  have h := two_mul_ginibreTriangularDimension_add k
  cases k with
  | zero => simp [ginibreTriangularDimension]
  | succ k =>
    rw [Nat.succ_sub_one]
    have e : (k+1)*k = 2 * ginibreTriangularDimension (k+1) := by nlinarith
    rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem definition19_volume (k : ℕ) :
    ginibreFlatCompactVolumeConstant k = definition19VolumeConstant k := by
  have h : 2 * (k*(k+1)/2) = k*(k+1) := by
    have he : k*(k+1) = 2*(ginibreTriangularDimension k+k) := by
      nlinarith [two_mul_ginibreTriangularDimension_add k]
    rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have h' : (k:ℝ)*((k:ℝ)+1)/2 = ((k*(k+1)/2:ℕ):ℝ) := by
    rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm _ (2:ℝ)]
    exact_mod_cast h.symm
  unfold ginibreFlatCompactVolumeConstant ginibreFlatLogFactorialConstant definition19VolumeConstant
  rw [Real.exp_sub, Real.exp_sum, h', ← Real.log_pow, Real.exp_log (by positivity)]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log
    (Nat.cast_pos.mpr (Nat.factorial_pos j))

theorem definition19_time (τ : ℝ) : τ / (2/3) = crossoverBrownianTime τ := by
  unfold crossoverBrownianTime
  ring

theorem definition19_prefactor (k : ℕ) (τ : ℝ) :
    let T := 3*τ/2
    crossoverCompactPrefactor k τ (ginibreFlatCompactVolumeConstant k) =
      ((definition19VolumeConstant k * (2*Real.pi*T)^((k:ℝ)^2/2) *
        Real.exp (-τ*k*((k:ℝ)^2-1)/16) : ℝ) : ℂ) * ginibreUnitarySpectralHeat k T 1 := by
  rw [definition19_volume]
  rfl

end NHBandPoisson
