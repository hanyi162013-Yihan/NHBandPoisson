module

public import PeriodicBands.OriginalAmplitudeEnergy
public import PeriodicBands.PivotSquareSampling

/-! # Literal full-array sampling and principal-block readouts for replacement -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

def principalReplacementOutsideLaw {m w : ℕ}
    (laws : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → RealEntryLaw) : Measure (PivotSquareOutside ℝ m w) :=
  (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (Sum.inl i) j).law))).prod
    (Measure.pi (fun i : Fin w => Measure.pi (fun j : Fin m => (laws (Sum.inr i) (Sum.inl j)).law)))

instance principalReplacementOutsideLaw_probability {m w : ℕ}
    (laws : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → RealEntryLaw) :
    IsProbabilityMeasure (principalReplacementOutsideLaw laws) := by
  unfold principalReplacementOutsideLaw
  infer_instance

def principalReplacementB {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℝ)
    (o : PivotSquareOutside ℝ m w) : Matrix (Fin w) (Fin m) ℂ :=
  fun i j => ((a (Sum.inr i) (Sum.inl j) * o.2 i j : ℝ) : ℂ)

def principalReplacementC {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℝ)
    (o : PivotSquareOutside ℝ m w) : Matrix (Fin m) (Fin w) ℂ :=
  fun i j => ((a (Sum.inl i) (Sum.inr j) * o.1 i (Sum.inr j) : ℝ) : ℂ)

def principalReplacementE {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℝ)
    (o : PivotSquareOutside ℝ m w) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ((a (Sum.inl i) (Sum.inl j) * o.1 i (Sum.inl j) : ℝ) : ℂ)

def principalReplacementWeights {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℝ) :
    Fin w → Fin w → ℝ := fun i j => Real.sqrt w * a (Sum.inr i) (Sum.inr j)

theorem principal_replacement_blocks_measurable {m w : ℕ}
    (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℝ) :
    Measurable (principalReplacementB a) ∧ Measurable (principalReplacementC a) ∧ Measurable (principalReplacementE a) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Measurable.of_eval_matrix <;> intro i j
  · change Measurable (fun o : PivotSquareOutside ℝ m w => ((a (Sum.inr i) (Sum.inl j) * o.2 i j : ℝ) : ℂ))
    fun_prop
  · change Measurable (fun o : PivotSquareOutside ℝ m w => ((a (Sum.inl i) (Sum.inr j) * o.1 i (Sum.inr j) : ℝ) : ℂ))
    fun_prop
  · change Measurable (fun o : PivotSquareOutside ℝ m w => ((a (Sum.inl i) (Sum.inl j) * o.1 i (Sum.inl j) : ℝ) : ℂ))
    fun_prop

theorem principal_replacement_array_decomposition {m w : ℕ} (hw : 0 < w)
    (a t : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℝ) :
    Matrix.fromBlocks (originalRectangularNoise (principalReplacementWeights a) (splitPivotSquare t).2)
      (principalReplacementB a (splitPivotSquare t).1) (principalReplacementC a (splitPivotSquare t).1)
      (principalReplacementE a (splitPivotSquare t).1) =
      (originalAmplitudeMatrix a t).submatrix (Equiv.sumComm (Fin w) (Fin m)) (Equiv.sumComm (Fin w) (Fin m)) := by
  have hSqrt : Real.sqrt (w : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw))
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, originalRectangularNoise, principalReplacementWeights,
      splitPivotSquare, Matrix.submatrix_apply, originalAmplitudeMatrix, Equiv.sumComm_apply, Sum.swap_inl]
    congr 1
    field_simp
  · rfl
  · rfl
  · rfl

theorem matrix_frobenius_sq_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℂ) : matrixFrobeniusSq (A.submatrix e e) = matrixFrobeniusSq A := by
  unfold matrixFrobeniusSq
  simp only [Matrix.submatrix_apply]
  calc
    _ = ∑ i : ι, ∑ j : κ, ‖A i (e j)‖ ^ 2 := e.sum_comp (fun i : ι => ∑ j : κ, ‖A i (e j)‖ ^ 2)
    _ = _ := Finset.sum_congr rfl (fun i _ => e.sum_comp (fun j => ‖A i j‖ ^ 2))

theorem normalized_log_det_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℂ) (z : ℂ) : normalizedLogDet (A.submatrix e e) z = normalizedLogDet A z := by
  have hShift : Matrix.scalar κ z - A.submatrix e e = (Matrix.scalar ι z - A).submatrix e e := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, e.injective.eq_iff]
  unfold normalizedLogDet characteristicDeterminant
  rw [hShift, Matrix.det_submatrix_equiv_self, Fintype.card_congr e]

theorem principal_replacement_outside_law_eq {m w : ℕ}
    (lawsX lawsY : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → RealEntryLaw)
    (hTop : ∀ i j, lawsX (Sum.inl i) j = lawsY (Sum.inl i) j)
    (hLeft : ∀ i j, lawsX (Sum.inr i) (Sum.inl j) = lawsY (Sum.inr i) (Sum.inl j)) :
    principalReplacementOutsideLaw lawsX = principalReplacementOutsideLaw lawsY := by
  unfold principalReplacementOutsideLaw
  simp_rw [hTop, hLeft]

theorem principal_replacement_coupled_readouts {Λ : Type*} [MeasurableSpace Λ] {m w : ℕ}
    (μ : Measure Λ)
    (lawsX lawsY : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → RealEntryLaw)
    (hTop : ∀ i j, lawsX (Sum.inl i) j = lawsY (Sum.inl i) j)
    (hLeft : ∀ i j, lawsX (Sum.inr i) (Sum.inl j) = lawsY (Sum.inr i) (Sum.inl j))
    (tX tY : Λ → (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℝ)
    (hX : MeasurePreserving tX μ (Measure.pi (fun i => Measure.pi (fun j => (lawsX i j).law))))
    (hY : MeasurePreserving tY μ (Measure.pi (fun i => Measure.pi (fun j => (lawsY i j).law))))
    (hShared : ∀ q, (splitPivotSquare (tX q)).1 = (splitPivotSquare (tY q)).1) :
    MeasurePreserving (fun q => ((splitPivotSquare (tX q)).1, (splitPivotSquare (tX q)).2)) μ
      ((principalReplacementOutsideLaw lawsX).prod (Measure.pi (fun i : Fin w => Measure.pi (fun j : Fin w => (lawsX (Sum.inr i) (Sum.inr j)).law)))) ∧
    MeasurePreserving (fun q => ((splitPivotSquare (tX q)).1, (splitPivotSquare (tY q)).2)) μ
      ((principalReplacementOutsideLaw lawsX).prod (Measure.pi (fun i : Fin w => Measure.pi (fun j : Fin w => (lawsY (Sum.inr i) (Sum.inr j)).law)))) := by
  have hSplitX := (split_pivot_square_measurePreserving (fun i j => (lawsX i j).law)).comp hX
  have hSplitY := (split_pivot_square_measurePreserving (fun i j => (lawsY i j).law)).comp hY
  refine ⟨hSplitX, ?_⟩
  have hFun : (fun q => ((splitPivotSquare (tX q)).1, (splitPivotSquare (tY q)).2)) =
      (fun q => splitPivotSquare (tY q)) := by
    funext q
    rw [hShared q]
  rw [hFun, principal_replacement_outside_law_eq lawsX lawsY hTop hLeft]
  exact hSplitY

end PeriodicBands
