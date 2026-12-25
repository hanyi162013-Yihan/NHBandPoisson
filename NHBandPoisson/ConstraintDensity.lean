module

public import NHBandPoisson.RowGaussian
public import NHBandPoisson.DiagonalDensity
public import NHBandPoisson.ScoreGradient

/-! Density of the eigenpair constraint and its ring energy (Lemma 2.2, Step 4). -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The unnormalized sum of masses in the three blocks entering a row. -/
noncomputable def neighborhoodMass (v : BandVector W ℓ) (b : Fin ℓ) : ℝ :=
  blockMass v ((finRotate ℓ).symm b) + blockMass v b + blockMass v (finRotate ℓ b)

theorem adjacent_iff_rotate [NeZero ℓ] (b c : Fin ℓ) :
    Adjacent b c ↔ c = (finRotate ℓ).symm b ∨ c = b ∨ c = finRotate ℓ b := by
  have hval (a : Fin ℓ) : (finRotate ℓ a).val = (a.val + 1) % ℓ := by
    rw [finRotate_apply, Fin.add_def]
    change (a.val + 1 % ℓ) % ℓ = (a.val + 1) % ℓ
    rw [Nat.add_mod_mod]
  have hf : (b.val + 1) % ℓ = c.val ↔ c = finRotate ℓ b := by
    rw [← hval]
    exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ congrArg Fin.val h.symm⟩
  have hb : (c.val + 1) % ℓ = b.val ↔ c = (finRotate ℓ).symm b := by
    rw [← hval]
    exact ⟨fun h ↦ (Equiv.eq_symm_apply _).mpr (Fin.ext h),
      fun h ↦ congrArg Fin.val ((Equiv.eq_symm_apply _).mp h)⟩
  unfold Adjacent
  rw [hf, hb, eq_comm (a := b) (b := c)]
  tauto

theorem finRotate_ne_self (hℓ : 3 ≤ ℓ) (b : Fin ℓ) :
    finRotate ℓ b ≠ b := by
  let _ : NeZero ℓ := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have hh : (1 : Fin ℓ) = 0 := by
    have he : b + 1 = b + 0 := by simpa only [add_zero] using h
    exact add_left_cancel he
  have hh' : (1 : Fin ℓ).val = (0 : Fin ℓ).val := congrArg Fin.val hh
  change 1 % ℓ = 0 at hh'
  rw [Nat.mod_eq_of_lt (show 1 < ℓ by omega)] at hh'
  omega

theorem finRotate_prev_ne_next (hℓ : 3 ≤ ℓ) (b : Fin ℓ) :
    (finRotate ℓ).symm b ≠ finRotate ℓ b := by
  let _ : NeZero ℓ := ⟨by omega⟩
  intro h
  have hh := congrArg (finRotate ℓ) h
  rw [Equiv.apply_symm_apply, finRotate_apply, finRotate_apply] at hh
  have he : b + 0 = b + (1 + 1) := by simpa only [add_zero, ← add_assoc] using hh
  have h2 : (0 : Fin ℓ) = 1 + 1 := add_left_cancel he
  have h₂ := congrArg Fin.val h2
  change 0 = (1 % ℓ + 1 % ℓ) % ℓ at h₂
  rw [Nat.mod_eq_of_lt (show 1 < ℓ by omega)] at h₂
  have hmod : (1 + 1) % ℓ = 2 := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at h₂
  omega

theorem rowComponentVariance_eq_mass (hℓ : 3 ≤ ℓ)
    (i : Site W ℓ) (v : BandVector W ℓ) :
    (rowComponentVariance i v : ℝ) = neighborhoodMass v i.1 / (6 * (W : ℝ)) := by
  let _ : NeZero ℓ := ⟨by omega⟩
  have hprev : (finRotate ℓ).symm i.1 ≠ i.1 := by
    intro h
    have he := congrArg (finRotate ℓ) h
    rw [Equiv.apply_symm_apply] at he
    exact finRotate_ne_self hℓ i.1 he.symm
  have hnext := finRotate_ne_self hℓ i.1
  have hpn := finRotate_prev_ne_next hℓ i.1
  unfold rowComponentVariance neighborhoodMass
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_sum, NNReal.coe_pow, coe_nnnorm]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  have hs := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun j : Site W ℓ ↦ Adjacent i.1 j.1) (fun j ↦ ‖v j‖ ^ 2)
  rw [← Finset.subtype_univ, hs, Finset.sum_filter, Fintype.sum_prod_type]
  have hb (b : Fin ℓ) :
      (∑ a : Fin W, if Adjacent i.1 b then ‖v (b, a)‖ ^ 2 else 0) =
        if Adjacent i.1 b then blockMass v b else 0 := by
    by_cases h : Adjacent i.1 b <;> simp [h, blockMass]
  simp_rw [hb]
  have hterm (b : Fin ℓ) :
      (if Adjacent i.1 b then blockMass v b else 0) =
        (if b = (finRotate ℓ).symm i.1 then blockMass v b else 0) +
          (if b = i.1 then blockMass v b else 0) +
          (if b = finRotate ℓ i.1 then blockMass v b else 0) := by
    by_cases h0 : b = (finRotate ℓ).symm i.1
    · simp only [h0, adjacent_iff_rotate, true_or, ite_true, hprev, hpn, ite_false, add_zero]
    by_cases h1 : b = i.1
    · simp only [h1, adjacent_iff_rotate, hprev.symm, hnext.symm, false_or, true_or,
        ite_true, ite_false, zero_add, add_zero]
    by_cases h2 : b = finRotate ℓ i.1
    · simp only [h2, adjacent_iff_rotate, hpn.symm, hnext, false_or, ite_true, ite_false,
        zero_add, eq_self]
    · simp only [adjacent_iff_rotate, h0, h1, h2, or_self, ite_false, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

noncomputable def rowActionDensity (v : BandVector W ℓ) (s : BandVector W ℓ) : ℝ≥0∞ :=
  ∏ i, circularGaussianDensity (rowComponentVariance i v) (s i)

theorem matrixLaw_mulVec_eq_withDensity (v : BandVector W ℓ)
    (hv : ∀ i, rowComponentVariance i v ≠ 0) :
    (matrixLaw W ℓ).map (fun A ↦ A *ᵥ v) = volume.withDensity (rowActionDensity v) := by
  have hfin (i : Site W ℓ) : IsFiniteMeasure
      ((volume : Measure ℂ).withDensity (circularGaussianDensity (rowComponentVariance i v))) := by
    rw [← circularGaussian_eq_withDensity (hv i)]
    infer_instance
  rw [matrixLaw_mulVec_map_pi]
  simp_rw [circularGaussian_eq_withDensity (hv _)]
  exact pi_eq_withDensity_prod _ (fun _ ↦ measurable_circularGaussianDensity _) hfin

theorem neighborhoodMass_pos (v : BandVector W ℓ) (b : Fin ℓ)
    (hv : ∀ k, 0 < blockMass v k) :
    0 < neighborhoodMass v b :=
  add_pos (add_pos (hv _) (hv _)) (hv _)

private theorem rowComponentVariance_pos (hℓ : 3 ≤ ℓ) (hW : 0 < W)
    (v : BandVector W ℓ) (hv : ∀ k, 0 < blockMass v k) (i : Site W ℓ) :
    0 < rowComponentVariance i v := by
  change 0 < (rowComponentVariance i v : ℝ)
  rw [rowComponentVariance_eq_mass hℓ]
  exact div_pos (neighborhoodMass_pos v i.1 hv) (by positivity)

/-- Constraint density at the prescribed row values, grouped block by block. -/
theorem rowActionDensity_at_smul (hℓ : 3 ≤ ℓ) (hW : 0 < W) (v : BandVector W ℓ)
    (hv : ∀ k, 0 < blockMass v k) (z : ℂ) :
    rowActionDensity v (z • v) =
      ENNReal.ofReal (∏ k, (3 * (W : ℝ) / (Real.pi * neighborhoodMass v k)) ^ W *
        Real.exp (-3 * (W : ℝ) * ‖z‖ ^ 2 * blockMass v k / neighborhoodMass v k)) := by
  let amplitude (k : Fin ℓ) := 3 * (W : ℝ) / (Real.pi * neighborhoodMass v k)
  let exponent (i : Site W ℓ) := -3 * (W : ℝ) * ‖z‖ ^ 2 * ‖v i‖ ^ 2 / neighborhoodMass v i.1
  have hp (k : Fin ℓ) : 0 < amplitude k := by
    unfold amplitude
    exact div_pos (by positivity) (mul_pos Real.pi_pos (neighborhoodMass_pos v k hv))
  have hrow (i : Site W ℓ) :
      circularGaussianDensity (rowComponentVariance i v) ((z • v) i) =
        ENNReal.ofReal (amplitude i.1 * Real.exp (exponent i)) := by
    rw [circularGaussianDensity_eq_radial (rowComponentVariance_pos hℓ hW v hv i),
      rowComponentVariance_eq_mass hℓ]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    dsimp [amplitude, exponent]
    have hS := (neighborhoodMass_pos v i.1 hv).ne'
    have hw : (W : ℝ) ≠ 0 := by positivity
    have hp := Real.pi_ne_zero
    congr 2
    · field_simp
      ring
    · congr 1
      field_simp
      ring
  rw [rowActionDensity]
  simp_rw [hrow]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
    mul_nonneg (hp i.1).le (Real.exp_pos _).le)]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro k _
  change (∏ a : Fin W, amplitude k * Real.exp (exponent (k, a))) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  unfold exponent blockMass
  rw [Finset.mul_sum, Finset.sum_div]

private theorem neighborhoodMass_div_eq_ratio (v : BandVector W ℓ)
    (hv : ∀ k, 0 < blockMass v k) (k : Fin ℓ) :
    neighborhoodMass v k / blockMass v k =
      neighborhoodRatio
        (logMassIncrements (fun i ↦ Real.log (blockMass v i)) ((finRotate ℓ).symm k))
        (logMassIncrements (fun i ↦ Real.log (blockMass v i)) k) := by
  unfold neighborhoodMass neighborhoodRatio logMassIncrements
  rw [Equiv.apply_symm_apply, neg_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_log (hv _), Real.exp_log (hv _), Real.exp_log (hv _), add_div, add_div,
    div_self (hv k).ne']
  ring

/-- The exact ring-energy factor in the constraint density before Gaussian regression. -/
theorem rowActionDensity_at_smul_eq_periodicEnergy
    (hℓ : 3 ≤ ℓ) (hW : 0 < W) (v : BandVector W ℓ)
    (hv : ∀ k, 0 < blockMass v k) (z : ℂ) :
    rowActionDensity v (z • v) =
      ENNReal.ofReal (((W : ℝ) / Real.pi * Real.exp (-‖z‖ ^ 2)) ^ (W * ℓ) *
        Real.exp (-(W : ℝ) *
          periodicEnergy (‖z‖ ^ 2) (logMassIncrements (fun k ↦ Real.log (blockMass v k)))) /
        ∏ k, blockMass v k ^ W) := by
  let y := logMassIncrements (fun k ↦ Real.log (blockMass v k))
  let D (k : Fin ℓ) := neighborhoodRatio (y ((finRotate ℓ).symm k)) (y k)
  let C := (W : ℝ) / Real.pi * Real.exp (-‖z‖ ^ 2)
  have hD (k : Fin ℓ) : 0 < D k := neighborhoodRatio_pos _ _
  have hS (k : Fin ℓ) : neighborhoodMass v k = D k * blockMass v k :=
    (div_eq_iff (hv k).ne').mp (neighborhoodMass_div_eq_ratio v hv k)
  rw [rowActionDensity_at_smul hℓ hW v hv]
  congr 1
  have hterm (k : Fin ℓ) :
      (3 * (W : ℝ) / (Real.pi * neighborhoodMass v k)) ^ W *
          Real.exp (-3 * (W : ℝ) * ‖z‖ ^ 2 * blockMass v k / neighborhoodMass v k) =
        C ^ W * Real.exp (-(W : ℝ) * ratioEnergy (‖z‖ ^ 2) (D k)) / blockMass v k ^ W := by
    have hshift : -(W : ℝ) * ratioEnergy (‖z‖ ^ 2) (D k) =
        (W : ℝ) * Real.log (3 / D k) +
          (W : ℝ) * ‖z‖ ^ 2 + (-3 * (W : ℝ) * ‖z‖ ^ 2 / D k) := by
      rw [ratioEnergy, Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (hD k).ne',
        Real.log_div (hD k).ne' (by norm_num : (3 : ℝ) ≠ 0)]
      ring
    have hex : -3 * (W : ℝ) * ‖z‖ ^ 2 * blockMass v k / neighborhoodMass v k =
        -3 * (W : ℝ) * ‖z‖ ^ 2 / D k := by
      rw [hS]
      field_simp [(hv k).ne', (hD k).ne']
    have hconstant : 3 * (W : ℝ) / (Real.pi * neighborhoodMass v k) =
        ((W : ℝ) / Real.pi) * (3 / D k) / blockMass v k := by
      rw [hS]
      field_simp [(hv k).ne', (hD k).ne', Real.pi_ne_zero]
    rw [hex, hconstant, hshift, Real.exp_add, Real.exp_add,
      Real.exp_nat_mul, Real.exp_log (div_pos (by norm_num) (hD k)), div_pow, mul_pow, show C =
        (W : ℝ) / Real.pi * Real.exp (-‖z‖ ^ 2) from rfl, mul_pow,
      ← Real.exp_nat_mul]
    have hcancel : Real.exp ((W : ℝ) * -‖z‖ ^ 2) * Real.exp ((W : ℝ) * ‖z‖ ^ 2) = 1 := by
      rw [← Real.exp_add, show (W : ℝ) * -‖z‖ ^ 2 + (W : ℝ) * ‖z‖ ^ 2 = 0 by ring,
        Real.exp_zero]
    calc
      _ = ((W : ℝ) / Real.pi) ^ W * (3 / D k) ^ W *
          (Real.exp ((W : ℝ) * -‖z‖ ^ 2) * Real.exp ((W : ℝ) * ‖z‖ ^ 2)) *
          Real.exp (-3 * (W : ℝ) * ‖z‖ ^ 2 / D k) / blockMass v k ^ W := by rw [hcancel]; ring
      _ = _ := by ring
  simp_rw [hterm, periodicEnergy, localEnergy, ← show y = logMassIncrements _ from rfl]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, ← Real.exp_sum, Finset.mul_sum]

end NHBandPoisson
