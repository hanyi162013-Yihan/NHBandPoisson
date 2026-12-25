module

public import NHBandPoisson.RevisedCoreShiftWindow

/-! Section 6.2, equation (6.8). For the endpoint mass ratio the
numerator and denominator are single block norms. Both are read on
the same homogeneous solution frame, so its scalar normalization cancels. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W n m : ℕ}

def revisedCoreReadBlock (H : Matrix (Site W n) (Fin (m+1)) ℂ) (a : Fin n) :=
  H.submatrix (fun y : Fin W ↦ (a,y)) id

def revisedCoreBlockQuot (i : Site W n) (k : Fin n) (T : BandMatrix W n) :=
  Real.sqrt (blockMass (T⁻¹.col i) k) / Real.sqrt (blockMass (T⁻¹.col i) i.1)

theorem measurable_revisedCoreBlockQuot (i : Site W n) (k : Fin n) :
    Measurable (revisedCoreBlockQuot i k) := by
  have hm : Measurable (fun T : BandMatrix W n ↦ T⁻¹.col i) :=
    measurable_pi_iff.mpr fun j ↦ measurable_complexMatrixInverse.eval_matrix (i:=j) (j:=i)
  exact ((continuous_blockMass k).measurable.comp hm).sqrt.div
    ((continuous_blockMass i.1).measurable.comp hm).sqrt

theorem revisedCoreBlockQuot_nonneg (i : Site W n) (k : Fin n) (T : BandMatrix W n) :
    0 ≤ revisedCoreBlockQuot i k T := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem revisedCore_block_read_norm (T : BandMatrix W n) (i : Site W n) (k : Fin n)
    (H : Matrix (Site W n) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ) (z : ℂ)
    (h : T⁻¹.col i = z • (H *ᵥ v)) :
    Real.sqrt (blockMass (T⁻¹.col i) k) =
      ‖z‖ * Real.sqrt (directionTotal (revisedCoreReadBlock H k *ᵥ v)) := by
  rw [h]
  simp only [blockMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem revisedCore_block_read_quot (T : BandMatrix W n) (i : Site W n) (k : Fin n)
    (H : Matrix (Site W n) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ) (z : ℂ) (hz : z ≠ 0)
    (h : T⁻¹.col i = z • (H *ᵥ v)) :
    revisedCoreBlockQuot i k T = Real.sqrt (directionTotal (revisedCoreReadBlock H k *ᵥ v)) /
      Real.sqrt (directionTotal (revisedCoreReadBlock H i.1 *ᵥ v)) := by
  rw [revisedCoreBlockQuot,revisedCore_block_read_norm _ _ _ H v z h,
    revisedCore_block_read_norm _ _ _ H v z h,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hz)]

theorem revisedCore_block_read_pos (T : BandMatrix W n) (i : Site W n)
    (H : Matrix (Site W n) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ) (z : ℂ)
    (h : T⁻¹.col i = z • (H *ᵥ v)) (ht : 0 < Real.sqrt (blockMass (T⁻¹.col i) i.1)) :
    0 < directionTotal (revisedCoreReadBlock H i.1 *ᵥ v) := by
  rw [revisedCore_block_read_norm _ _ _ H v z h] at ht
  exact Real.sqrt_pos.mp (pos_of_mul_pos_right ht (norm_nonneg _))

theorem revisedCore_block_source_pos (T : BandMatrix W n) (i : Site W n) (h : T⁻¹ i i ≠ 0) :
    0 < Real.sqrt (blockMass (T⁻¹.col i) i.1) := by
  apply Real.sqrt_pos.mpr
  have hi : ‖T⁻¹ i i‖^2 ≤ blockMass (T⁻¹.col i) i.1 :=
    Finset.single_le_sum (f:=fun a : Fin W ↦ ‖T⁻¹ (i.1,a) i‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.2)
  exact (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le hi

theorem ae_revisedCore_block_source_pos (hW : 0 < W) (i : Site W n) (a : Fin n) (w : ℂ) :
    (∀ᵐ X ∂openMatrixLaw W n,
      0 < Real.sqrt (blockMass ((revisedCorePartialShift a w X)⁻¹.col i) i.1)) ∧
    (∀ᵐ X ∂openMatrixLaw W n,
      0 < Real.sqrt (blockMass ((shiftedBandMatrix X w)⁻¹.col i) i.1)) := by
  exact ⟨(ae_revisedCorePartialShift hW i a w).mono fun _ h ↦
      revisedCore_block_source_pos _ i h.2.2,
    (ae_openResolventEntry_ne_zero hW w i i).mono fun _ h ↦ revisedCore_block_source_pos _ i h⟩

end NHBandPoisson
