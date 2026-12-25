module

public import NHBandPoisson.GinibreRankOneBlockMassChartError
public import NHBandPoisson.GinibrePhysicalGramSimplexAlignment

/-! The rank-one block-flatness observable is read directly from the
normalized Gram field and is controlled by the tangent prefix deviation. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l n m : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "X" => GinibreHermitianComponent 1→RingIncrements (l+1)

def ginibreRankOneGramMassDeviation (B : J→M) : ℝ :=
  ‖fun i : J ↦ (l+1:ℝ)*(B i 0 0).re-1‖

theorem measurable_ginibreRankOneGramMassDeviation :
    Measurable (ginibreRankOneGramMassDeviation (l:=l)) := by
  apply Measurable.norm
  exact measurable_pi_iff.mpr fun i ↦ ((Complex.measurable_re.comp
    (measurable_pi_apply i).eval_matrix).const_mul (l+1:ℝ)).sub_const 1

theorem ginibreRankOneBlockMassDev_eq_gram (d : (Fin 1⊕Fin m)≃Site (1+n) (l+1))
    (u : ComplexUnitary (Fin 1⊕Fin m)) :
    ginibreRankOneBlockMassDev d u=ginibreRankOneGramMassDeviation
      (schurFlagRingBlockMass d (schurFlagUnitaryColumns u)) := by
  unfold ginibreRankOneBlockMassDev ginibreRankOneGramMassDeviation
  rw [Nat.cast_succ]

set_option maxHeartbeats 5100000 in
theorem ginibreRankOneGramMassDeviation_le_prefix (x : X) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let d := ginibreFrameActualPrefixDeviation x
    ginibreRankOneGramMassDeviation B≤32*d*(1+d)^4 := by
  intro B d
  let H := ginibreFramePhysicalPrefix x
  let L := (l+1:ℝ)
  have hL : 0<L := by unfold L; positivity
  have hd : 0≤d := ginibreFrameActualPrefixDeviation_nonneg x
  have hB (i : J) : B i = (L⁻¹:ℝ) • (H i*(H i)ᴴ) := by
    change ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x)) i= _
    rw [← congrFun (ginibreFramePhysicalAmplitude_gram_eq_normalizedCone x) i]
    have h := ginibreFramePhysicalAmplitude_site_gram x i
    dsimp only at h
    rw [ginibreFrameClosedAnchoredReadout_gram x i] at h
    unfold H
    unfold ginibreFramePhysicalPrefix ginibreMassNormalizedFrame at h ⊢
    simpa only [L,Nat.cast_succ,Matrix.conjTranspose_mul,Matrix.mul_assoc] using h
  have hnorm (i : J) : ‖H i‖≤(1+d)^2 := by
    simpa only [H,d,Nat.cast_zero,zero_add,Real.sqrt_one,one_mul] using
      (norm_ginibreFramePhysicalPrefix_le_polynomial (k:=0) x i)
  unfold ginibreRankOneGramMassDeviation
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hR : (l+1:ℝ)*(B i 0 0).re-1=((H i*(H i)ᴴ-1) 0 0).re := by
    rw [hB i]
    change L*(((L⁻¹:ℝ) • (H i*(H i)ᴴ)) 0 0).re-1=_
    simp only [Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Matrix.sub_apply,Complex.sub_re,Matrix.one_apply_eq,Complex.one_re,
      ← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
  rw [hR,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_entry_le_ginibreL2OperatorNorm _ 0 0).trans ?_)
  by_cases hSmall : d≤1/6
  · have hLoc : ‖H i-1‖≤8*d := by
      simpa only [Nat.cast_one,one_mul,H,d] using
        norm_ginibreFramePhysicalPrefix_sub_one_le (k:=1) (by decide) x
          (by simpa only [Nat.cast_one,one_mul] using hSmall) i
    have hBound : ‖H i‖≤1+8*d := by
      have h := norm_le_norm_sub_add (H i) (1:M)
      rw [norm_one] at h
      exact h.trans ((add_le_add_left hLoc 1).trans_eq (add_comm _ _))
    have ha : ‖(H i)ᴴ-1‖≤8*d := by
      rw [← Matrix.conjTranspose_one,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
      exact hLoc
    rw [show H i*(H i)ᴴ-1=(H i-1)*(H i)ᴴ+((H i)ᴴ-1) by noncomm_ring]
    calc
      _ ≤ ‖H i-1‖*‖(H i)ᴴ‖+‖(H i)ᴴ-1‖ := (norm_add_le _ _).trans
        (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ (8*d)*(1+8*d)+8*d := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact add_le_add (mul_le_mul hLoc hBound (norm_nonneg _) (by positivity)) ha
      _ ≤ 32*d := by nlinarith only [hd,hSmall,mul_nonneg hd (sub_nonneg.mpr hSmall)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hd]))
  · have hP : 1≤(1+d)^4 := one_le_pow₀ (by linarith only [hd])
    calc
      _ ≤ ‖H i*(H i)ᴴ‖+‖(1:M)‖ := norm_sub_le _ _
      _ ≤ (1+d)^4+1 := by
        rw [norm_one]
        apply add_le_add_left
        refine (norm_mul_le _ _).trans ?_
        rw [Matrix.l2_opNorm_conjTranspose,show (1+d)^4=(1+d)^2*(1+d)^2 by ring]
        exact mul_le_mul (hnorm i) (hnorm i) (norm_nonneg _) (by positivity)
      _ ≤ 2*(1+d)^4 := by linarith only [hP]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [lt_of_not_ge hSmall]

end NHBandPoisson
