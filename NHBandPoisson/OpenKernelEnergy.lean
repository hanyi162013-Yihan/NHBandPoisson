module

public import NHBandPoisson.OpenKernelBlockDensity

/-! The open-path kernel energy and its exact Gaussian factors. -/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Fraction of the omitted block's squared norm in the omitted output
direction when it is a coordinate vector. -/
noncomputable def openKernelOmissionShare (v : BandVector W ℓ) (i : Site W ℓ) : ℝ :=
  ‖v i‖ ^ 2 / blockMass v i.1

noncomputable def openKernelEnergyCoefficient (q θ : ℝ) (i : Site W ℓ) (b : Fin ℓ) : ℝ :=
  if b = i.1 then (1-θ)*q else q

/-- The kernel-line potential in (D.1), with the terminal Gaussian
energy coefficient adjusted for the missing output equation. -/
noncomputable def openKernelEnergyWithOmission (q θ : ℝ) (i : Site W ℓ)
    (v : BandVector W ℓ) : ℝ :=
  ∑ b, ratioEnergy (openKernelEnergyCoefficient q θ i b)
    (openKernelNeighborMass v b / blockMass v b)

noncomputable def openKernelEnergy (q : ℝ) (i : Site W ℓ) (v : BandVector W ℓ) : ℝ :=
  openKernelEnergyWithOmission q (openKernelOmissionShare v i) i v

theorem kernelLocalEnergyFactor (W : ℕ) (q μ S : ℝ) (hμ : 0 < μ) (hS : 0 < S) :
    S⁻¹ ^ W * Real.exp (-(3*(W : ℝ)) * (q * (μ/S))) =
      μ⁻¹ ^ W * (3 : ℝ)⁻¹ ^ W * Real.exp (-(W : ℝ) * q) *
        Real.exp (-(W : ℝ) * ratioEnergy q (S/μ)) := by
  let D := S / μ
  have hD : 0 < D := div_pos hS hμ
  have hD₃ : 0 < D/3 := by positivity
  have hs : μ * D = S := by dsimp only [D]; field_simp
  have hd : μ / S = 1 / D := by dsimp only [D]; field_simp
  have hLog : Real.exp (-(W : ℝ) * Real.log (D/3)) = ((D/3)⁻¹) ^ W := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hD₃, inv_pow]
  have hExp :
      Real.exp (-(W : ℝ)*q) * Real.exp (-(W : ℝ)*ratioEnergy q D) =
        Real.exp (-(W : ℝ)*Real.log (D/3)) * Real.exp (-(3*(W : ℝ))*(q*(μ/S))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hd]
    unfold ratioEnergy
    ring
  symm
  calc
    _ = μ⁻¹ ^ W * (3 : ℝ)⁻¹ ^ W * Real.exp (-(W : ℝ) * Real.log (D/3)) *
        Real.exp (-(3*(W : ℝ)) * (q * (μ/S))) := by
      change ((μ⁻¹ ^ W * (3 : ℝ)⁻¹ ^ W) * Real.exp (-(W : ℝ)*q)) *
        Real.exp (-(W : ℝ)*ratioEnergy q D) = _
      rw [mul_assoc (μ⁻¹ ^ W * (3 : ℝ)⁻¹ ^ W), hExp, ← mul_assoc]
    _ = _ := by
      rw [hLog, ← mul_pow, ← mul_pow]
      congr 2
      have hthree : (3 : ℝ)⁻¹ * (D/3)⁻¹ = D⁻¹ := by field_simp [hD.ne']
      rw [mul_assoc, hthree, ← hs]
      field_simp [hμ.ne',hD.ne']


private theorem sum_openKernelAdjustedMass (q : ℝ) (i : Site W ℓ) (v : BandVector W ℓ) (p : ℝ)
    (hμ : ∀ b, 0 < blockMass v b) (hS : ∀ b, 0 < openKernelNeighborMass v b) :
    (∑ b, openKernelEnergyCoefficient q (p / blockMass v i.1) i b *
      (blockMass v b / openKernelNeighborMass v b)) =
      q * ((∑ b, blockMass v b / openKernelNeighborMass v b) -
        p / openKernelNeighborMass v i.1) := by
  let μ := blockMass v
  let S := openKernelNeighborMass v
  have h (b : Fin ℓ) :
      openKernelEnergyCoefficient q (p / blockMass v i.1) i b * (μ b / S b) =
        q * (μ b / S b) - (if b = i.1 then q * (p / S i.1) else 0) := by
    by_cases hb : b = i.1
    · subst b
      simp only [openKernelEnergyCoefficient, ite_true]
      change (1-p / μ i.1) * q * (μ i.1 / S i.1) =
        q * (μ i.1 / S i.1) - q * (p / S i.1)
      have hm : μ i.1 ≠ 0 := (hμ i.1).ne'
      have hs : S i.1 ≠ 0 := (hS i.1).ne'
      field_simp [hm,hs]
    · simp [openKernelEnergyCoefficient, hb]
  change (∑ b, openKernelEnergyCoefficient q (p / blockMass v i.1) i b * (μ b / S b)) =
    q * ((∑ b, μ b / S b) - p / S i.1)
  rw [Finset.sum_congr rfl (fun b _ ↦ h b), Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp
  ring

set_option maxHeartbeats 850000 in
/-- The Gaussian constraint factor of (D.1), with all mass-independent
constants shown for the complex component variance convention. -/
theorem openKernelBlockActionFormula_eq_energy (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (v : BandVector W ℓ) (p : ℝ) (hμ : ∀ b, 0 < blockMass v b) :
    let σ : ℝ := ((6 * (W : ℝ≥0))⁻¹ : ℝ≥0)
    let q := ‖z‖ ^ 2
    let Q := openKernelEnergyCoefficient q (p / blockMass v i.1) i
    openKernelBlockActionFormula z i v p =
      ENNReal.ofReal (((2 * Real.pi * σ)⁻¹) ^ Fintype.card (DeletedSite i) *
        (3 : ℝ)⁻¹ ^ (W*ℓ) * Real.exp (-(W : ℝ) * ∑ b, Q b) *
        (openKernelNeighborMass v i.1 * ∏ b, (blockMass v b)⁻¹ ^ W) *
        Real.exp (-(W : ℝ) * openKernelEnergyWithOmission q (p / blockMass v i.1) i v)) := by
  let σ : ℝ := (((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
  let q : ℝ := ‖z‖ ^ 2
  let Q := openKernelEnergyCoefficient q (p / blockMass v i.1) i
  let S := openKernelNeighborMass v
  let μ := blockMass v
  let V := openKernelEnergyWithOmission q (p / blockMass v i.1) i v
  let C : ℝ := (2 * Real.pi * σ)⁻¹
  have hS (b : Fin ℓ) : 0 < S b := (hμ b).trans_le (blockMass_le_openKernelNeighborMass v b)
  have hWc : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hq : ‖z‖ ^ 2 / (2*σ) = 3*(W : ℝ)*q := by
    dsimp only [q,σ]
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
    norm_num
    field_simp [hWc]
    ring
  have hExp : Real.exp (-(‖z‖ ^ 2 / (2*σ)) *
        ((∑ b, μ b / S b) - p / S i.1)) =
      ∏ b, Real.exp (-(3*(W : ℝ)) * (Q b * (μ b / S b))) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, sum_openKernelAdjustedMass q i v p hμ hS, hq]
    congr 1
    ring
  have hFactor : (∏ b, (S b)⁻¹ ^ W) *
      (∏ b, Real.exp (-(3*(W : ℝ)) * (Q b * (μ b / S b)))) =
      (∏ b, (μ b)⁻¹ ^ W) * (3 : ℝ)⁻¹ ^ (W*ℓ) * 
        Real.exp (-(W : ℝ)*∑ b, Q b) * Real.exp (-(W : ℝ)*V) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [kernelLocalEnergyFactor W (Q _) (μ _) (S _) (hμ _) (hS _)]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      ← Real.exp_sum, ← Real.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  change openKernelBlockActionFormula z i v p = ENNReal.ofReal
    (C ^ Fintype.card (DeletedSite i) * (3 : ℝ)⁻¹ ^ (W*ℓ) *
      Real.exp (-(W : ℝ) * ∑ b, Q b) * (S i.1 * ∏ b, (μ b)⁻¹ ^ W) * Real.exp (-(W : ℝ)*V))
  change ENNReal.ofReal (C^Fintype.card (DeletedSite i) * (S i.1 * ∏ b, (S b)⁻¹ ^ W) *
    Real.exp (-(‖z‖ ^ 2 / (2*σ)) * ((∑ b, μ b / S b) - p / S i.1))) = _
  rw [hExp]
  congr 1
  calc
    _ = C^Fintype.card (DeletedSite i) * S i.1 *
        ((∏ b, (S b)⁻¹ ^ W) * ∏ b, Real.exp (-(3*(W : ℝ))*(Q b*(μ b/S b)))) := by ring
    _ = _ := by rw [hFactor]; ring

/-- The Gaussian constraint factor for a coordinate omitted from
the output, as a special case of the direction-dependent formula. -/
theorem openKernelRawActionDensity_eq_energy (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (v : BandVector W ℓ) (hμ : ∀ b, 0 < blockMass v b) :
    let σ : ℝ := ((6 * (W : ℝ≥0))⁻¹ : ℝ≥0)
    let q := ‖z‖ ^ 2
    let Q := openKernelEnergyCoefficient q (openKernelOmissionShare v i) i
    openKernelRawActionDensity z i v =
      ENNReal.ofReal (((2 * Real.pi * σ)⁻¹) ^ Fintype.card (DeletedSite i) *
        (3 : ℝ)⁻¹ ^ (W*ℓ) * Real.exp (-(W : ℝ) * ∑ b, Q b) *
        (openKernelNeighborMass v i.1 * ∏ b, (blockMass v b)⁻¹ ^ W) *
        Real.exp (-(W : ℝ) * openKernelEnergy q i v)) := by
  have hS (b : Fin ℓ) : 0 < openKernelNeighborMass v b :=
    (hμ b).trans_le (blockMass_le_openKernelNeighborMass v b)
  rw [openKernelRawActionDensity_eq_block_formula hW z i v hS]
  exact openKernelBlockActionFormula_eq_energy hW z i v (‖v i‖^2) hμ

end NHBandPoisson
