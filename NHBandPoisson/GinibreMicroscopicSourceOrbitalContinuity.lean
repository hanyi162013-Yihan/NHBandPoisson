module

public import NHBandPoisson.GinibreMicroscopicSourceBounds
public import NHBandPoisson.GinibreUnitaryChordalDistance

/-! Moving a unitary height changes its bounded microscopic orbital
trace by at most a constant times the chordal displacement. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreMatrixEntrywiseNorm_le_sqrt_hilbertSchmidt (X : M) :
    ‖X‖≤Real.sqrt (ginibreHilbertSchmidtSq X) := by
  apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i j
  have h := (Finset.single_le_sum (fun v _ ↦ sq_nonneg (‖X i v‖)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg (fun v _ ↦ sq_nonneg (‖X w v‖)))
      (Finset.mem_univ i))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' X),ginibreHilbertSchmidtSq_eq_sum]
  exact h

theorem norm_trace_ginibreConjugatedSource_sub_le_chordal (D : M) (u v : U) :
    ‖(ginibreConjugatedSource D u*Dᴴ).trace-(ginibreConjugatedSource D v*Dᴴ).trace‖≤
      2*(k:ℝ)^4*‖D‖^2*ginibreUnitaryChordalLength (v⁻¹*u) := by
  let X := ginibreConjugatedSource D u-ginibreConjugatedSource D v
  have hu : ‖u.val‖≤1 := (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one u)
  have hv : ‖v.valᴴ‖≤1 := by rw [Matrix.norm_conjTranspose]; exact
    (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one v)
  have hDiff : ‖u.val-v.val‖≤ginibreUnitaryChordalLength (v⁻¹*u) := by
    rw [ginibreUnitaryChordalLength_inv_mul]
    exact ginibreMatrixEntrywiseNorm_le_sqrt_hilbertSchmidt _
  have hX : X=(u.val-v.val)ᴴ*D*u.val+v.valᴴ*D*(u.val-v.val) := by
    unfold X ginibreConjugatedSource
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have hX₀ : ‖X‖≤2*(k:ℝ)^2*‖D‖*‖u.val-v.val‖ := by
    rw [hX]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖(u.val-v.val)ᴴ*D*u.val‖≤(k:ℝ)^2*‖D‖*‖u.val-v.val‖ := by
      calc
        _ ≤ (k:ℝ)*‖(u.val-v.val)ᴴ*D‖*‖u.val‖ := norm_mul_matrix_entrywise_le _ _
        _ ≤ (k:ℝ)*((k:ℝ)*‖(u.val-v.val)ᴴ‖*‖D‖)*1 := by
          gcongr
          exact norm_mul_matrix_entrywise_le _ _
        _ = _ := by rw [Matrix.norm_conjTranspose]; ring
    have h₂ : ‖v.valᴴ*D*(u.val-v.val)‖≤(k:ℝ)^2*‖D‖*‖u.val-v.val‖ := by
      calc
        _ ≤ (k:ℝ)*‖v.valᴴ*D‖*‖u.val-v.val‖ := norm_mul_matrix_entrywise_le _ _
        _ ≤ (k:ℝ)*((k:ℝ)*1*‖D‖)*‖u.val-v.val‖ := by
          gcongr
          exact (norm_mul_matrix_entrywise_le _ _).trans (by gcongr)
        _ = _ := by ring
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  rw [← Matrix.trace_sub,← Matrix.sub_mul]
  change ‖(X*Dᴴ).trace‖≤_
  calc
    _ ≤ (k:ℝ)*‖X*Dᴴ‖ := norm_trace_le_card_mul_entrywise_norm _
    _ ≤ (k:ℝ)*((k:ℝ)*‖X‖*‖D‖) := by
      rw [← Matrix.norm_conjTranspose D]
      gcongr
      exact norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*((k:ℝ)*(2*(k:ℝ)^2*‖D‖*ginibreUnitaryChordalLength (v⁻¹*u))*‖D‖) := by
      gcongr
      exact hX₀.trans (mul_le_mul_of_nonneg_left hDiff (by positivity))
    _ = _ := by ring

end NHBandPoisson
