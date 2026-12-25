module

public import NHBandPoisson.CrossoverPositivePhysicalDefectSites

/-! A fixed positive increment enters only a fixed number of local row
polynomials. Its charge stays linear in the positive site action. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

set_option maxHeartbeats 4200000 in
theorem prod_crossoverPhysicalDefectRowFrameCost_le
    (x : X) (D S : Finset J)
    (hSmall : ∀ i ∉ D, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ 1/8) :
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B (i : J) := (1+‖g i‖+‖h i‖)^4
    let c := ∑ i ∈ D, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    (∏ i ∈ S, B i*B (next i)) ≤ (5:ℝ)^(8*S.card)*Real.exp (8*c) := by
  intro g h B c
  let y := ginibreFrameClosedTangentField x
  let e (i : J) := if i∈D then (1+crossoverPositiveDefectSiteCost (y i)/
    schurScalarCoercivityConstant)/2 else 0
  have he (i : J) : 0 ≤ e i := by
    unfold e
    split_ifs
    · exact div_nonneg (add_nonneg zero_le_one (div_nonneg
        (crossoverPositiveDefectSiteCost_nonneg _) schurScalarCoercivityConstant_pos.le)) (by norm_num)
    · exact le_rfl
  have hNorm (i : J) : ‖ginibreFrameTriangular (y i)‖ ≤ 2*Real.exp (e i) ∧
      ‖(ginibreFrameTriangular (y i))⁻¹‖ ≤ 2*Real.exp (e i) := by
    by_cases hi : i∈D
    · have h := ginibreFrameTriangular_norms_le_exp_positiveDefectSiteCost (y i)
      simp only [e,ite_eq_left hi]
      exact ⟨h.1.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num)),
        h.2.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num))⟩
    · have h := norm_ginibreFrameTriangular_and_inv_sub_one_le_size _ (hSmall i hi)
      have h₁ (U : M) : ‖U‖ ≤ ‖U-1‖+1 := by
        simpa only [sub_add_cancel,norm_one] using norm_add_le (U-1) (1:M)
      simp only [e,ite_eq_right hi,Real.exp_zero,mul_one]
      exact ⟨(h₁ _).trans (by linarith only [h.1,hSmall i hi]),
        (h₁ _).trans (by linarith only [h.2,hSmall i hi])⟩
  have hB (i : J) : B i ≤ (5:ℝ)^4*Real.exp (4*(e (prev i)+e i)) := by
    obtain ⟨hg,hh⟩ := ginibreFramePhysicalPrefix_relative_fields x i
    have hL : ‖g i‖ ≤ 2*Real.exp (e (prev i)) := by unfold g ginibrePhysicalFrameBackward; rw [hg]; exact (hNorm _).2
    have hR : ‖h i‖ ≤ 2*Real.exp (e i) := by unfold h ginibrePhysicalFrameForward; rw [hh]; exact (hNorm _).1
    let t := Real.exp (e (prev i)+e i)
    have ht : 1 ≤ t := Real.one_le_exp (add_nonneg (he _) (he _))
    have ht₁ : Real.exp (e (prev i)) ≤ t := Real.exp_le_exp.mpr (le_add_of_nonneg_right (he i))
    have ht₂ : Real.exp (e i) ≤ t := Real.exp_le_exp.mpr (le_add_of_nonneg_left (he _))
    have hPoint : 1+‖g i‖+‖h i‖ ≤ 5*t := by linarith only [hL,hR,ht,ht₁,ht₂]
    exact (pow_le_pow_left₀ (by positivity) hPoint 4).trans_eq (by
      rw [mul_pow,← Real.exp_nat_mul]
      rfl)
  let A (i : J) := 4*(e (prev i)+e i+e (prev (next i))+e (next i))
  have hA₀ (i : J) : 0 ≤ A i := by unfold A; positivity [he i,he (prev i),he (prev (next i)),he (next i)]
  have hPoint (i : J) : B i*B (next i) ≤ (5:ℝ)^8*Real.exp (A i) := by
    refine (mul_le_mul (hB i) (hB (next i)) (by unfold B; positivity) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_add,← Real.exp_add]
    congr 2
    unfold A
    ring
  have hSum : ∑ i ∈ S, A i ≤ 8*c := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hA₀ i)).trans_eq ?_
    unfold A
    simp only [Equiv.symm_apply_apply,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [Equiv.sum_comp prev e,Equiv.sum_comp next e]
    have heSum : ∑ i, e i = c/2 := by
      unfold e c
      rw [← Finset.sum_filter,show (Finset.univ.filter (fun i => i ∈ D))=D from by ext; simp,
        Finset.sum_div]
    rw [heSum]
    ring
  refine (Finset.prod_le_prod₀ (fun i _ => by unfold B; positivity) (fun i _ => hPoint i)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,← pow_mul,← Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSum) (by positivity)

end NHBandPoisson
