module

public import NHBandPoisson.RevisedCoreDirichlet

/-! Recover the exact end-source columns from the response matrix on
the space of homogeneous interior solutions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

def revisedCoreTraces (hn : 2 ≤ n) (w : ℂ) (X : BandMatrix W n) (b : Fin 2) :
    BandMatrix W 2 :=
  (revisedCoreFrame hn w X).submatrix (revisedCorePair W hn b) id

def revisedCoreTarget (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (X : BandMatrix W n) :
    Matrix (RevisedCoreIndex W k) (Site W 2) ℂ :=
  (revisedCoreFrame hn w X).submatrix Subtype.val id

def revisedCoreEndMap (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (b : Fin 2) (X : BandMatrix W n) :=
  revisedCoreEvaluator (revisedCoreTarget hn k w X) (revisedCoreTraces hn w X) b

theorem revisedCoreEndMap_uses (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (b : Fin 2) :
    RevisedCoreUsesRows {i | ¬ revisedCoreEnd i} (revisedCoreEndMap (W:=W) hn k w b) := by
  intro X Y h
  unfold revisedCoreEndMap revisedCoreTarget revisedCoreTraces revisedCoreFrame
  rw [revisedCoreDirichlet_uses W n w X Y h]

theorem measurable_revisedCoreEndMap (W : ℕ) (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (b : Fin 2) :
    Measurable (revisedCoreEndMap (W:=W) hn k w b) := by
  let V (b : Fin 2) (X : BandMatrix W n) := revisedCoreTraces hn w X b
  have hm := measurable_revisedCoreFrame W hn w
  have hv (b : Fin 2) : Measurable (V b) :=
    Measurable.of_eval_matrix _ fun i j ↦ hm.eval_matrix (i:=revisedCorePair W hn b i) (j:=j)
  have hp : Measurable (revisedCoreTarget (W:=W) hn k w) :=
    Measurable.of_eval_matrix _ fun i j ↦ hm.eval_matrix (i:=i.val) (j:=j)
  have hc (b : Fin 2) : Measurable (fun X ↦ (V b X)ᴴ) :=
    continuous_id.matrix_conjTranspose.measurable.comp (hv b)
  have hg : Measurable (fun X : BandMatrix W n ↦ revisedCoreGram (revisedCoreTraces hn w X)) :=
    Measurable.of_eval_matrix _ fun i j ↦
      ((measurable_matrixMul_complex (hc 0) (hv 0)).eval_matrix (i:=i) (j:=j)).add
        ((measurable_matrixMul_complex (hc 1) (hv 1)).eval_matrix (i:=i) (j:=j))
  exact measurable_matrixMul_complex
    (measurable_matrixMul_complex hp (measurable_complexMatrixInverse.comp hg)) (hc b)

/-- The restriction of any solution is a linear combination of the two
boundary pair traces, uniformly over all homogeneous solutions. -/
theorem revisedCoreEndMap_eq (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (X : BandMatrix W n)
    (hX : (revisedCoreDirichlet w X).det ≠ 0)
    (hg : IsUnit (revisedCoreGram (revisedCoreTraces hn w X)).det)
    (v : BandVector W n)
    (hv : ∀ i : Site W n, ¬ revisedCoreEnd i.1 → (shiftedBandMatrix X w *ᵥ v) i = 0) :
    revisedCoreWindow k v =
      (revisedCoreEndMap hn k w 0 X).toEuclideanLin
        (WithLp.toLp 2 (v ∘ revisedCorePair W hn 0)) +
      (revisedCoreEndMap hn k w 1 X).toEuclideanLin
        (WithLp.toLp 2 (v ∘ revisedCorePair W hn 1)) := by
  let z := v ∘ revisedCoreEnds W hn
  have he := revisedCoreFrame_solution hn w X hX v hv
  have ht (b : Fin 2) :
      revisedCoreTraces hn w X b *ᵥ z = v ∘ revisedCorePair W hn b :=
    funext fun i ↦ (congrFun he (revisedCorePair W hn b i)).symm
  have hp : revisedCoreTarget hn k w X *ᵥ z =
      fun i : RevisedCoreIndex W k ↦ v i.val :=
    funext fun i ↦ (congrFun he i.val).symm
  have h := revisedCoreEvaluator_apply (revisedCoreTarget hn k w X)
    (revisedCoreTraces hn w X) hg z
  rw [ht,ht,hp] at h
  exact congrArg (WithLp.toLp 2) h

theorem revisedCoreRefill_column (hn : 2 ≤ n) (w : ℂ) (x : OpenDirectedEntry W n → ℂ)
    (hX : (revisedCoreDirichlet w (assembleOpen x)).det ≠ 0) (Z : BandMatrix W 2)
    (hY : (revisedCoreCompletion w (revisedCoreRefill hn x Z)).det ≠ 0)
    (i : Site W 2) :
    let e := revisedCoreEnds W hn
    let C := revisedCoreCompletion w (revisedCoreRefill hn x Z)
    C⁻¹.col (e i) = revisedCoreFrame hn w (assembleOpen x) *ᵥ (C⁻¹.col (e i) ∘ e) := by
  intro e C
  apply revisedCoreFrame_solution _ _ _ hX
  intro j hj
  have hrow : shiftedBandMatrix (assembleOpen x) w j = C j := by
    funext s
    unfold C
    rw [revisedCoreCompletion_interior w _ j hj]
    simp [shiftedBandMatrix,revisedCoreRefill_interior hn x Z j hj s]
  have hne : j ≠ e i := fun he ↦ hj ((revisedCoreEnds_range hn j).mp ⟨i,he.symm⟩)
  change shiftedBandMatrix (assembleOpen x) w j ⬝ᵥ C⁻¹.col (e i) = 0
  rw [hrow]
  change (C * C⁻¹) j (e i) = 0
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hY),Matrix.one_apply_ne hne]

theorem revisedCoreRefill_right_inverse (hn : 2 ≤ n) (w : ℂ) (x : OpenDirectedEntry W n → ℂ)
    (hX : (revisedCoreDirichlet w (assembleOpen x)).det ≠ 0) (Z : BandMatrix W 2)
    (hY : (revisedCoreCompletion w (revisedCoreRefill hn x Z)).det ≠ 0) :
    let e := revisedCoreEnds W hn
    let C := revisedCoreCompletion w (revisedCoreRefill hn x Z)
    revisedCoreRestrict (revisedCoreTraces hn w (assembleOpen x)) Z * C⁻¹.submatrix e e = 1 := by
  intro e C
  let V := revisedCoreTraces hn w (assembleOpen x)
  let Y := revisedCoreRefill hn x Z
  ext i j
  let v := C⁻¹.col (e j)
  have h := revisedCoreRefill_column hn w x hX Z hY j
  have he : V i.1 *ᵥ (v ∘ e) = v ∘ revisedCorePair W hn i.1 :=
    funext fun k ↦ (congrFun h (revisedCorePair W hn i.1 k)).symm
  have hr : Y (e i) = C (e i) := funext fun k ↦
    (revisedCoreCompletion_end w Y (e i) (revisedCoreEndBlock_end hn i.1) k).symm
  change (Z i ᵥ* V i.1) ⬝ᵥ (v ∘ e) = _
  rw [← Matrix.dotProduct_mulVec,he,← revisedCoreRefill_end_sum hn x Z]
  change Y (e i) ⬝ᵥ v = _
  rw [hr]
  change (C*C⁻¹) (e i) (e j) = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hY)]
  simp [Matrix.one_apply,e.injective.eq_iff]

theorem revisedCoreRefill_response (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (x : OpenDirectedEntry W n → ℂ) (hX : (revisedCoreDirichlet w (assembleOpen x)).det ≠ 0)
    (Z : BandMatrix W 2) (hY : (revisedCoreCompletion w (revisedCoreRefill hn x Z)).det ≠ 0)
    (i : Site W 2) :
    let C := revisedCoreCompletion w (revisedCoreRefill hn x Z)
    let M := revisedCoreRestrict (revisedCoreTraces hn w (assembleOpen x)) Z
    ‖revisedCoreImage (revisedCoreTarget hn k w (assembleOpen x)) i M⁻¹‖ / Real.sqrt W =
      revisedCoreNorm (Function.Embedding.refl _) (revisedCoreEnds W hn i) k 0 C := by
  intro C M
  have hu := revisedCoreRefill_right_inverse hn w x hX Z hY
  have hc := revisedCoreRefill_column hn w x hX Z hY i
  have hE : revisedCoreImage (revisedCoreTarget hn k w (assembleOpen x)) i M⁻¹ =
      revisedCoreWindow k (C⁻¹.col (revisedCoreEnds W hn i)) := by
    rw [Matrix.inv_eq_right_inv hu]
    exact PiLp.ext fun j ↦ (congrFun hc j.val).symm
  rw [hE,revisedCoreNorm,show shiftedBandMatrix C 0 = C by simp [shiftedBandMatrix]]
  rfl

end NHBandPoisson
