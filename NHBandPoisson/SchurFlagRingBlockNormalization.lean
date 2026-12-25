module

public import NHBandPoisson.SchurFlagRingBlockTrace

/-! The scaled covariance and trace factors of Proposition 10.2. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

def schurFlagRingBlockCovariance (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) (i : Fin L) :
    Matrix (Fin k) (Fin k) ℂ :=
  (1 / 3 : ℂ) • schurFlagRingRawBlockCovariance d V i

def schurFlagRingSchurCost (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  ∑ i : Fin L, (Aᴴ * schurFlagRingBlockMass d V i * A * (schurFlagRingBlockCovariance d V i)⁻¹).trace.re

private theorem ringRawBlockFactor_eq_scaled
    (hW : 0 < W) (C H : Matrix (Fin k) (Fin k) ℂ) (hC : C.PosDef) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let D := (1/3 : ℂ) • C
    ((2*Real.pi*(σ : ℝ))⁻¹ ^ (k*W) *
      Real.exp (-(H*C⁻¹).trace.re / (2*(σ : ℝ)))) / C.det.re^W =
      ((W : ℝ)/Real.pi) ^ (k*W) * Real.exp (-(W : ℝ)*(H*D⁻¹).trace.re) / D.det.re^W := by
  intro σ D
  have hDet : 0 < C.det.re := by
    have h := hC.posSemidef.det_nonneg
    obtain ⟨hR,hI⟩ := Complex.nonneg_iff.mp h
    exact lt_of_le_of_ne hR (fun hz ↦ (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit |>.ne_zero
      (Complex.ext hz.symm hI.symm))
  have hInv : D⁻¹ = (3 : ℂ) • C⁻¹ := by
    let a : ℂˣ := Units.mk0 (1/3 : ℂ) (by norm_num)
    have ha : (↑a⁻¹ : ℂ) = 3 := by unfold a; norm_num
    calc
      _ = a⁻¹ • C⁻¹ := Matrix.inv_smul' C a ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
      _ = _ := by
        change (↑a⁻¹ : ℂ) • C⁻¹ = _
        rw [ha]
  have hDr : D.det.re = (3 : ℝ)⁻¹^k * C.det.re := by
    rw [show D = (1/3 : ℂ) • C from rfl,Matrix.det_smul,Fintype.card_fin]
    have h₀ : (1/3 : ℂ)^k = ((3 : ℝ)⁻¹^k : ℝ) := by
      rw [Complex.ofReal_pow]
      congr 1
      rw [Complex.ofReal_inv,Complex.ofReal_ofNat,one_div]
    rw [h₀,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hE : (H*D⁻¹).trace.re = 3 * (H*C⁻¹).trace.re := by
    rw [hInv,Matrix.mul_smul,Matrix.trace_smul]
    change ((3 : ℂ) * (H*C⁻¹).trace).re = _
    simp [Complex.mul_re]
  have hw : (W : ℝ) ≠ 0 := by positivity
  have hσ : (σ : ℝ) = (6 * (W : ℝ))⁻¹ := by
    unfold σ
    norm_num
  have hN : (2*Real.pi*(σ : ℝ))⁻¹ = 3 * ((W : ℝ) / Real.pi) := by
    rw [hσ]
    field_simp [Real.pi_pos.ne',hw]
    ring
  have hExp : -(H*C⁻¹).trace.re / (2*(σ : ℝ)) = -(W : ℝ)*(H*D⁻¹).trace.re := by
    rw [hσ,hE]
    field_simp [hw]
    ring
  rw [hN,hExp,hDr,mul_pow,mul_pow,← pow_mul,inv_pow]
  field_simp [hDet.ne']

set_option maxHeartbeats 1800000 in
theorem schurFlagRowConstraintDensity_eq_ringBlockTrace
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) V r).det ≠ 0) :
    schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) q ((6 * (W : ℝ≥0))⁻¹) V A =
      ENNReal.ofReal (((W : ℝ)/Real.pi) ^ (k*(L*W)) *
        Real.exp (-(W : ℝ) * schurFlagRingSchurCost d V A) /
        ∏ i : Fin L, (schurFlagRingBlockCovariance d V i).det.re^W) := by
  rw [schurFlagRowConstraintDensity_eq_ringRawBlockTrace d q hW V A (by positivity) hV]
  let C (i : Fin L) := schurFlagRingBlockCovariance d V i
  let T (i : Fin L) := schurFlagRingBlockMass d V i
  have hEq (i : Fin L) := ringRawBlockFactor_eq_scaled hW (schurFlagRingRawBlockCovariance d V i)
    (Aᴴ * T i * A) (schurFlagRingRawBlockCovariance_posDef d q hW V hV i)
  dsimp only at hEq
  change (∏ i : Fin L, ENNReal.ofReal (((2*Real.pi*(((6*(W:ℝ≥0))⁻¹):ℝ))⁻¹ ^ (k*W) *
        Real.exp (-((Aᴴ*T i*A)*(schurFlagRingRawBlockCovariance d V i)⁻¹).trace.re /
        (2*(((6*(W:ℝ≥0))⁻¹):ℝ)))) /
        (schurFlagRingRawBlockCovariance d V i).det.re^W)) = _
  have hProduct : (∏ i : Fin L, ENNReal.ofReal (((2*Real.pi*(((6*(W:ℝ≥0))⁻¹):ℝ))⁻¹ ^ (k*W) *
        Real.exp (-((Aᴴ*T i*A)*(schurFlagRingRawBlockCovariance d V i)⁻¹).trace.re /
        (2*(((6*(W:ℝ≥0))⁻¹):ℝ)))) /
        (schurFlagRingRawBlockCovariance d V i).det.re^W)) =
      ∏ i : Fin L, ENNReal.ofReal (((W : ℝ)/Real.pi) ^ (k*W) *
        Real.exp (-(W : ℝ)*((Aᴴ*T i*A)*(C i)⁻¹).trace.re) / (C i).det.re^W) :=
    Finset.prod_congr rfl (fun i _ ↦ congrArg ENNReal.ofReal (hEq i))
  rw [hProduct]
  have hG (i : Fin L) : 0 ≤ (C i).det.re := by
    have h := (schurFlagRingRawBlockCovariance_posDef d q hW V hV i).posSemidef
    have hC : (C i).PosSemidef := by
      change ((1/3 : ℂ) • schurFlagRingRawBlockCovariance d V i).PosSemidef
      exact h.smul (Complex.nonneg_iff.mpr ⟨by norm_num,by norm_num⟩)
    exact (Complex.nonneg_iff.mp hC.det_nonneg).1
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
    exact div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
      (pow_nonneg (hG i) _)),
    Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← pow_mul,← Real.exp_sum,← Finset.mul_sum]
  have he : k*W*L = k*(L*W) := by ring
  rw [he]
  rfl

end NHBandPoisson
