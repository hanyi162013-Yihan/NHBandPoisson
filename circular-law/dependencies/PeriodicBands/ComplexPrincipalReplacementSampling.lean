module

public import PeriodicBands.ComplexAmplitudeEnergy
public import PeriodicBands.ComplexNoisePolynomialCutoff
public import PeriodicBands.PrincipalReplacementSampling
public import PeriodicBands.PivotSquareSampling

/-! # Literal full-array sampling and principal-block readouts for replacement -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

def complexPrincipalReplacementOutsideLaw {m w : ℕ}
    (laws : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → CenteredUnitLaw) : Measure (PivotSquareOutside ℂ m w) :=
  (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (Sum.inl i) j).law))).prod
    (Measure.pi (fun i : Fin w => Measure.pi (fun j : Fin m => (laws (Sum.inr i) (Sum.inl j)).law)))

instance complexPrincipalReplacementOutsideLaw_probability {m w : ℕ}
    (laws : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → CenteredUnitLaw) :
    IsProbabilityMeasure (complexPrincipalReplacementOutsideLaw laws) := by
  unfold complexPrincipalReplacementOutsideLaw
  infer_instance

def complexPrincipalReplacementB {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ)
    (o : PivotSquareOutside ℂ m w) : Matrix (Fin w) (Fin m) ℂ :=
  fun i j => a (Sum.inr i) (Sum.inl j) * o.2 i j

def complexPrincipalReplacementC {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ)
    (o : PivotSquareOutside ℂ m w) : Matrix (Fin m) (Fin w) ℂ :=
  fun i j => a (Sum.inl i) (Sum.inr j) * o.1 i (Sum.inr j)

def complexPrincipalReplacementE {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ)
    (o : PivotSquareOutside ℂ m w) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => a (Sum.inl i) (Sum.inl j) * o.1 i (Sum.inl j)

def complexPrincipalReplacementWeights {m w : ℕ} (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ) :
    Fin w → Fin w → ℂ := fun i j => (Real.sqrt w : ℂ) * a (Sum.inr i) (Sum.inr j)

theorem complex_principal_replacement_blocks_measurable {m w : ℕ}
    (a : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ) :
    Measurable (complexPrincipalReplacementB a) ∧ Measurable (complexPrincipalReplacementC a) ∧ Measurable (complexPrincipalReplacementE a) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Measurable.of_eval_matrix <;> intro i j
  · change Measurable (fun o : PivotSquareOutside ℂ m w => a (Sum.inr i) (Sum.inl j) * o.2 i j)
    fun_prop
  · change Measurable (fun o : PivotSquareOutside ℂ m w => a (Sum.inl i) (Sum.inr j) * o.1 i (Sum.inr j))
    fun_prop
  · change Measurable (fun o : PivotSquareOutside ℂ m w => a (Sum.inl i) (Sum.inl j) * o.1 i (Sum.inl j))
    fun_prop

theorem complex_principal_replacement_array_decomposition {m w : ℕ} (hw : 0 < w)
    (a t : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ) :
    Matrix.fromBlocks (complexRectangularNoise (complexPrincipalReplacementWeights a) (splitPivotSquare t).2)
      (complexPrincipalReplacementB a (splitPivotSquare t).1) (complexPrincipalReplacementC a (splitPivotSquare t).1)
      (complexPrincipalReplacementE a (splitPivotSquare t).1) =
      (complexAmplitudeMatrix a t).submatrix (Equiv.sumComm (Fin w) (Fin m)) (Equiv.sumComm (Fin w) (Fin m)) := by
  have hSqrt : (Real.sqrt (w : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw)).ne'
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, complexRectangularNoise, complexPrincipalReplacementWeights,
      splitPivotSquare, Matrix.submatrix_apply, complexAmplitudeMatrix, Equiv.sumComm_apply, Sum.swap_inl]
    field_simp
  · rfl
  · rfl
  · rfl

theorem complex_principal_replacement_outside_law_eq {m w : ℕ}
    (lawsX lawsY : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → CenteredUnitLaw)
    (hTop : ∀ i j, lawsX (Sum.inl i) j = lawsY (Sum.inl i) j)
    (hLeft : ∀ i j, lawsX (Sum.inr i) (Sum.inl j) = lawsY (Sum.inr i) (Sum.inl j)) :
    complexPrincipalReplacementOutsideLaw lawsX = complexPrincipalReplacementOutsideLaw lawsY := by
  unfold complexPrincipalReplacementOutsideLaw
  simp_rw [hTop, hLeft]

theorem complex_principal_replacement_coupled_readouts {Λ : Type*} [MeasurableSpace Λ] {m w : ℕ}
    (μ : Measure Λ)
    (lawsX lawsY : (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → CenteredUnitLaw)
    (hTop : ∀ i j, lawsX (Sum.inl i) j = lawsY (Sum.inl i) j)
    (hLeft : ∀ i j, lawsX (Sum.inr i) (Sum.inl j) = lawsY (Sum.inr i) (Sum.inl j))
    (tX tY : Λ → (Fin m ⊕ Fin w) → (Fin m ⊕ Fin w) → ℂ)
    (hX : MeasurePreserving tX μ (Measure.pi (fun i => Measure.pi (fun j => (lawsX i j).law))))
    (hY : MeasurePreserving tY μ (Measure.pi (fun i => Measure.pi (fun j => (lawsY i j).law))))
    (hShared : ∀ q, (splitPivotSquare (tX q)).1 = (splitPivotSquare (tY q)).1) :
    MeasurePreserving (fun q => ((splitPivotSquare (tX q)).1, (splitPivotSquare (tX q)).2)) μ
      ((complexPrincipalReplacementOutsideLaw lawsX).prod (Measure.pi (fun i : Fin w => Measure.pi (fun j : Fin w => (lawsX (Sum.inr i) (Sum.inr j)).law)))) ∧
    MeasurePreserving (fun q => ((splitPivotSquare (tX q)).1, (splitPivotSquare (tY q)).2)) μ
      ((complexPrincipalReplacementOutsideLaw lawsX).prod (Measure.pi (fun i : Fin w => Measure.pi (fun j : Fin w => (lawsY (Sum.inr i) (Sum.inr j)).law)))) := by
  have hSplitX := (split_pivot_square_measurePreserving (fun i j => (lawsX i j).law)).comp hX
  have hSplitY := (split_pivot_square_measurePreserving (fun i j => (lawsY i j).law)).comp hY
  refine ⟨hSplitX, ?_⟩
  have hFun : (fun q => ((splitPivotSquare (tX q)).1, (splitPivotSquare (tY q)).2)) =
      (fun q => splitPivotSquare (tY q)) := by
    funext q
    rw [hShared q]
  rw [hFun, complex_principal_replacement_outside_law_eq lawsX lawsY hTop hLeft]
  exact hSplitY

end PeriodicBands
