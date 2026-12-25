module

public import NHBandPoisson.GinibreWishartMatrixConcentration
public import Mathlib.Algebra.Order.Chebyshev

/-! The entrywise Wishart chart lies inside a fixed translated positive cone. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

private theorem norm_quadratic_le_of_entry_bounds (B : M) (v : F → ℂ) {η : ℝ}
    (hη : 0 ≤ η) (hB : ∀ i j, ‖B i j‖ ≤ η) :
    ‖star v ⬝ᵥ (B *ᵥ v)‖ ≤ ((k:ℝ)*η)*directionLengthSq v := by
  have hPoint (i j : F) : ‖star (v i)*(B i j*v j)‖ ≤ η*(‖v i‖*‖v j‖) := by
    rw [norm_mul,norm_mul,norm_star]
    calc
      _ ≤ ‖v i‖*(η*‖v j‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  calc
    _ = ‖∑ i : F, ∑ j : F, star (v i)*(B i j*v j)‖ := by
      simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum]
    _ ≤ ∑ i : F, ∑ j : F, ‖star (v i)*(B i j*v j)‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : F, ∑ j : F, η*(‖v i‖*‖v j‖) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hPoint i j
    _ = η*(∑ i : F, ‖v i‖)^2 := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]
    _ ≤ _ := by
      have h := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : F ↦ ‖v i‖)
      rw [Finset.card_univ,Fintype.card_fin,← directionLengthSq] at h
      rw [mul_comm (k:ℝ) η,mul_assoc]
      exact mul_le_mul_of_nonneg_left h hη

private theorem star_dotProduct_self_re_eq_length (v : F → ℂ) :
    (star v ⬝ᵥ v).re=directionLengthSq v := by
  unfold dotProduct directionLengthSq
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply,mul_comm]
  change (v i*(starRingEnd ℂ) (v i)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem ginibreMatrix_sub_scalar_posSemidef_of_dist_one (R : M) (hR : R.IsHermitian)
    {η c : ℝ} (hη : 0 < η) (hc : (k:ℝ)*η ≤ 1-c) (h : dist R 1 < η) :
    (R-(c:ℂ) • (1:M)).PosSemidef := by
  let B := R-1
  let A := R-(c:ℂ) • (1:M)
  have hA := hR.sub ((Matrix.isHermitian_one (n:=F) (α:=ℂ)).smul
    (show IsSelfAdjoint (c:ℂ) by
      rw [isSelfAdjoint_iff]
      exact Complex.conj_ofReal _))
  have hB (i j : F) : ‖B i j‖ ≤ η := by
    have hᵢ := (dist_pi_lt_iff hη).mp h i
    have hᵢⱼ := (dist_pi_lt_iff hη).mp hᵢ j
    exact (show ‖R i j-(1:M) i j‖ < η by rwa [← dist_eq_norm]).le
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro v
  have hA' : A = B+((1-c:ℝ):ℂ) • (1:M) := by
    unfold A B
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    abel
  change 0 ≤ star v ⬝ᵥ (A *ᵥ v)
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,(hA.im_star_dotProduct_mulVec_self v).symm⟩
  have hQ := norm_quadratic_le_of_entry_bounds B v hη.le hB
  have hRe : -((k:ℝ)*η)*directionLengthSq v ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
    have h := (Complex.abs_re_le_norm _).trans hQ
    linarith [neg_le_of_abs_le h]
  rw [hA',Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,
    dotProduct_smul,Complex.add_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,star_dotProduct_self_re_eq_length]
  have hm := mul_le_mul_of_nonneg_right hc (directionLengthSq_nonneg v)
  linarith only [hRe,hm]

/-- The probability of failing a fixed positive cone bound is exponentially small. -/
theorem measureReal_ginibreWishart_below_cone (r : ℕ) {c ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hc : (k:ℝ)*(4*ε) ≤ 1-c) :
    (ginibreScaledWishartLaw (r+1) (r+1) k).real
      {R : M | ¬(R-(c:ℂ) • (1:M)).PosSemidef} ≤
      (2*(k:ℝ)^2)*(
        Real.exp (-((ε-Real.log (1+ε))*(r+1))) +
          Real.exp (-((-ε-Real.log (1-ε))*(r+1)))) := by
  let ν := ginibreScaledWishartLaw (r+1) (r+1) k
  let _ : IsProbabilityMeasure ν := by
    let w : ℝ := r+1
    have hf : Measurable (fun R : M ↦ (w⁻¹:ℝ) • R) := (continuous_id.const_smul w⁻¹).measurable
    exact (Measure.isProbabilityMeasure_map_iff (μ := complexWishartLaw (r+1) k)
      hf.aemeasurable).mpr inferInstance
  apply le_trans _ (measureReal_ginibreWishart_matrix_far (k:=k) r hε hε₁)
  apply ENNReal.toReal_mono (measure_ne_top ν _)
  apply measure_mono_ae
  filter_upwards [ae_ginibreScaledWishartLaw_isHermitian (r+1) (r+1) k] with R hR
  intro h
  exact le_of_not_gt fun hd ↦ h
    (ginibreMatrix_sub_scalar_posSemidef_of_dist_one R hR (by positivity) hc hd)

end NHBandPoisson
