module

public import NHBandPoisson.RevisedCoreShiftMean
public import NHBandPoisson.RevisedCoreSourceWindow

/-! Read the homogeneous ratio on the two projective frames.
The source window always includes every nonzero entry of its row. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {m : ℕ}

def revisedCoreWindowQuot (i : Site W n) (k : Fin n) (T : BandMatrix W n) :=
  ‖revisedCoreInverseWindow i k T‖ / ‖revisedCoreInverseWindow i i.1 T‖

theorem measurable_revisedCoreWindowQuot (i : Site W n) (k : Fin n) :
    Measurable (revisedCoreWindowQuot i k) :=
  (measurable_revisedCoreInverseWindow _ _).norm.div (measurable_revisedCoreInverseWindow _ _).norm

theorem revisedCoreWindowQuot_nonneg (i : Site W n) (k : Fin n) (T : BandMatrix W n) :
    0 ≤ revisedCoreWindowQuot i k T := div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem revisedCore_window_read_norm (T : BandMatrix W n) (i : Site W n) (k : Fin n)
    (H : Matrix (Site W n) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ) (z : ℂ)
    (h : T⁻¹.col i = z • (H *ᵥ v)) :
    ‖revisedCoreInverseWindow i k T‖ =
      ‖z‖ * Real.sqrt (directionTotal (revisedCoreRead H k *ᵥ v)) := by
  rw [revisedCore_read_window _ _ _ H v z h,norm_smul]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  rfl

theorem revisedCore_window_read_quot (T : BandMatrix W n) (i : Site W n) (k : Fin n)
    (H : Matrix (Site W n) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ) (z : ℂ) (hz : z ≠ 0)
    (h : T⁻¹.col i = z • (H *ᵥ v)) :
    revisedCoreWindowQuot i k T = Real.sqrt (directionTotal (revisedCoreRead H k *ᵥ v)) /
      Real.sqrt (directionTotal (revisedCoreRead H i.1 *ᵥ v)) := by
  rw [revisedCoreWindowQuot,revisedCore_window_read_norm _ _ _ H v z h,
    revisedCore_window_read_norm _ _ _ H v z h,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hz)]

theorem revisedCore_window_read_pos (T : BandMatrix W n) (i : Site W n)
    (H : Matrix (Site W n) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ) (z : ℂ)
    (h : T⁻¹.col i = z • (H *ᵥ v)) (ht : 0 < ‖revisedCoreInverseWindow i i.1 T‖) :
    0 < directionTotal (revisedCoreRead H i.1 *ᵥ v) := by
  rw [revisedCore_window_read_norm _ _ _ H v z h] at ht
  exact Real.sqrt_pos.mp (pos_of_mul_pos_right ht (norm_nonneg _))

theorem ae_revisedCore_source_pos (hW : 0 < W) (i : Site W n) (a : Fin n) (w : ℂ) :
    (∀ᵐ X ∂openMatrixLaw W n,
      0 < ‖revisedCoreInverseWindow i i.1 (revisedCorePartialShift a w X)‖) ∧
    (∀ᵐ X ∂openMatrixLaw W n,
      0 < ‖revisedCoreInverseWindow i i.1 (shiftedBandMatrix X w)‖) := by
  rw [← eventually_and]
  filter_upwards [ae_revisedCorePartialShift hW i a w,ae_openMatrixLaw_supported W n,
    ae_open_shiftedBandMatrix_det_ne_zero hW w] with X h hs hd
  have hs₁ (j : Site W n) (hj : ¬ OpenAdjacent i.1 j.1) : shiftedBandMatrix X w i j = 0 := by
    have hij : i ≠ j := fun he ↦ hj (Or.inl (congrArg Prod.fst he))
    simp [shiftedBandMatrix,hij,hs i j hj]
  refine ⟨revisedCore_source_window_pos _ i h.1 ?_,revisedCore_source_window_pos _ i hd hs₁⟩
  intro j hj
  by_cases he : i.1 = a <;>
    simp [revisedCorePartialShift,directionRefresh,he,hs i j hj,hs₁ j hj]

end NHBandPoisson

