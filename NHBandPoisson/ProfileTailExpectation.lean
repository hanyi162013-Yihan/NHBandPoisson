module

public import NHBandPoisson.ProfileAnnulusExpectation

/-! Expected product mass at all distances beyond a prescribed scale. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- All ordered pairs at distance at least `4r`. -/
def profileTailPairs (n r : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter (fun p ↦ 4 * r ≤ cyclicBlockDistance p.1 p.2)

/-- Product mass of pairs across the specified distance scale. -/
noncomputable def profileTailMass {n : ℕ} (x : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ p ∈ profileTailPairs n r, profilePairWeight x p

theorem profileTailMass_nonneg {n : ℕ} (x : Fin n → ℝ) (r : ℕ) : 0 ≤ profileTailMass x r :=
  Finset.sum_nonneg fun p _ ↦ profilePairWeight_nonneg x p

theorem continuous_profileTailMass (n r : ℕ) :
    Continuous (fun x : Fin n → ℝ ↦ profileTailMass x r) :=
  continuous_finsetSum _ fun p _ ↦ continuous_profilePairWeight p

private theorem profileTailPairs_empty (n r : ℕ) (hr : n + 1 ≤ r) : profileTailPairs n r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  have h' := cyclicBlockDistance_le_half p.1 p.2
  omega

theorem profileTailMass_eq_annulus_add {n : ℕ} (x : Fin n → ℝ) (r : ℕ) :
    profileTailMass x r = profileAnnulusMass x r + profileTailMass x (2 * r) := by
  classical
  have hu : profileTailPairs n r = profileAnnulusPairs n r ∪ profileTailPairs n (2 * r) := by
    ext p
    simp only [profileTailPairs, profileAnnulusPairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hd : Disjoint (profileAnnulusPairs n r) (profileTailPairs n (2 * r)) := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    have h₁ := ((Finset.mem_filter.mp h₁).2).2
    have h₂ := (Finset.mem_filter.mp h₂).2
    omega
  unfold profileTailMass profileAnnulusMass
  rw [hu, Finset.sum_union hd]

private theorem sqrt_half_le (a : ℝ) (ha : 0 ≤ a) : Real.sqrt (a / 2) ≤ 3 / 4 * Real.sqrt a := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt ha]
  linarith

/-- The dyadic annulus estimates sum to a uniform conditional product-tail bound. -/
theorem lintegral_pinnedLogProfile_tail_le (m n : ℕ) (hn : 4 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    (∫⁻ x, ENNReal.ofReal (profileTailMass x r) ∂pinnedLogProfileLaw m n z) ≤
      ENNReal.ofReal (10000 * Real.sqrt (((m + 1 : ℕ) : ℝ) / (r : ℝ))) := by
  by_cases h : n + 1 ≤ r
  · simp [profileTailMass, profileTailPairs_empty n r h]
  · let ν := pinnedLogProfileLaw m n z
    let a : ℝ := ((m + 1 : ℕ) : ℝ) / (r : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hAnn : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (profileAnnulusMass x r)) :=
      ENNReal.measurable_ofReal.comp (continuous_profileAnnulusMass n r).measurable
    have hdecomp : (∫⁻ x, ENNReal.ofReal (profileTailMass x r) ∂ν) =
        (∫⁻ x, ENNReal.ofReal (profileAnnulusMass x r) ∂ν) +
          ∫⁻ x, ENNReal.ofReal (profileTailMass x (2 * r)) ∂ν := by
      simp_rw [profileTailMass_eq_annulus_add (r := r), ENNReal.ofReal_add
        (profileAnnulusMass_nonneg _ _) (profileTailMass_nonneg _ _)]
      exact lintegral_add_left hAnn _
    have hRec := lintegral_pinnedLogProfile_tail_le m n hn z hz (2 * r) (by omega)
    have hSqrt : Real.sqrt (((m + 1 : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ)) ≤ 3 / 4 * Real.sqrt a := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), ← div_div]
      exact sqrt_half_le a ha
    calc
      _ = _ := hdecomp
      _ ≤ ENNReal.ofReal (2500 * Real.sqrt a) +
          ENNReal.ofReal (10000 * Real.sqrt (((m + 1 : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ))) :=
        add_le_add (lintegral_pinnedLogProfile_annulus_le m n hn z hz hr) hRec
      _ ≤ ENNReal.ofReal (10000 * Real.sqrt a) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        linarith only [hSqrt]
termination_by n + 1 - r
decreasing_by omega

end NHBandPoisson
