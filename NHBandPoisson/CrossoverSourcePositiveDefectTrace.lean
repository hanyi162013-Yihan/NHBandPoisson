module

public import NHBandPoisson.CrossoverSourcePositiveTaperedLocal
public import NHBandPoisson.SchurFlagTraceLogBound

/-! Trace–determinant coercivity of the translated source holds on all
positive masses. The determinant fixes the scalar in the lower bound. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem crossoverSourcePositiveTrace_det_lower (F S A : M) (hF : F.PosDef) (hS : S.PosDef)
    {q : ℝ} (hq : 0 ≤ q) (hDet : ‖A.det‖^2 = q^Fintype.card I) :
    q*((Fintype.card I:ℝ)-(Real.log S.det.re-Real.log F.det.re)) ≤ (Aᴴ*F*A*S⁻¹).trace.re := by
  by_cases hq₀ : q=0
  · rw [hq₀,zero_mul]
    exact (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _
      (hF.posSemidef.conjTranspose_mul_mul_same A) hS.inv.posSemidef)).1
  have hq' : 0<q := lt_of_le_of_ne hq (Ne.symm hq₀)
  let Q := ((q⁻¹:ℝ):ℂ) • (Aᴴ*F*A)
  have hNZ : A.det ≠ 0 := by
    intro hz
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at hDet
    exact (pow_ne_zero _ hq₀) hDet.symm
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hNZ)
  have hQ : Q.PosDef := (hF.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hA)).smul
    (Complex.pos_iff.mpr ⟨inv_pos.mpr hq',by simp⟩)
  have hDet' : Q.det=F.det := by
    unfold Q
    rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
    have hA' : star A.det*A.det=((q^Fintype.card I:ℝ):ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hDet]
    calc
      _ = ((↑(q⁻¹:ℝ):ℂ)^Fintype.card I)*(star A.det*A.det)*F.det := by ring
      _ = _ := by rw [hA',← Complex.ofReal_pow,← Complex.ofReal_mul,← mul_pow,
        inv_mul_cancel₀ hq₀,one_pow,Complex.ofReal_one,one_mul]
  have h := log_det_re_sub_le_trace_mul_inv_sub_card Q S hQ hS
  rw [hDet'] at h
  have hTrace : (Q*S⁻¹).trace.re = q⁻¹*(Aᴴ*F*A*S⁻¹).trace.re := by
    unfold Q
    rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  rw [hTrace] at h
  rw [mul_comm q]
  apply (le_div_iff₀ hq').1
  rw [div_eq_inv_mul]
  linarith only [h]

theorem crossoverSourcePositiveSiteCost_one_le (e : Equiv.Perm (ι : Type*))
    (H : ι → Mˣ) (i : ι) :
    crossoverSourcePositiveSiteCost e H 1 i ≤ 3*(Fintype.card I:ℝ) := by
  let F := frameMassGram ∘ H
  let S := frameMassThreePointAverage e F
  have hS := frameMassThreePointAverage_posDef e F (fun i ↦ frameMassGram_posDef (H i)) i
  have hA : (3:ℂ) • S i-F i=F (e.symm i)+F (e i) := by
    unfold S frameMassThreePointAverage
    rw [smul_smul,show (3:ℂ)*(1/3)=1 by norm_num,one_smul]
    abel
  have hB : ((3:ℂ) • S i-F i).PosSemidef := by
    rw [hA]
    exact ((frameMassGram_posDef (H (e.symm i))).add (frameMassGram_posDef (H (e i)))).posSemidef
  have h := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _ hB hS.inv.posSemidef)).1
  have hInv : S i*(S i)⁻¹=1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  rw [Matrix.sub_mul,Matrix.smul_mul,hInv,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one] at h
  rw [smul_eq_mul,show (3:ℂ)=(↑(3:ℝ):ℂ) by norm_num,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,sub_nonneg] at h
  simp only [crossoverSourcePositiveSiteCost,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  exact h

theorem crossoverSourcePositiveSiteCost_sub_le (e : Equiv.Perm (ι : Type*))
    (H : ι → Mˣ) (A B : M) (i : ι) :
    crossoverSourcePositiveSiteCost e H (A-B) i ≤
      2*(crossoverSourcePositiveSiteCost e H A i+crossoverSourcePositiveSiteCost e H B i) := by
  have h := crossoverSourcePositiveSiteCost_nonneg e H (A+B) i
  have hEq : crossoverSourcePositiveSiteCost e H (A-B) i + crossoverSourcePositiveSiteCost e H (A+B) i =
      2*(crossoverSourcePositiveSiteCost e H A i+crossoverSourcePositiveSiteCost e H B i) := by
    simp only [crossoverSourcePositiveSiteCost,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,
      Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_add,
      Complex.add_re,Complex.sub_re]
    ring
  linarith only [h,hEq]

end NHBandPoisson
