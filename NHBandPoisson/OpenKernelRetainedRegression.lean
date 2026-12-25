module

public import NHBandPoisson.OpenKernelRegressionScale
public import NHBandPoisson.OpenKernelRowAssembly

/-! The retained rows in the fixed-parameter chart are the retained rows
of the full shifted regression. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem sum_mask_openKernelActive {R : Type*} [AddCommMonoid R] (r : Site W ℓ)
    (f : Site W ℓ → R) :
    (∑ j, if OpenAdjacent r.1 j.1 then f j else 0) =
      ∑ j : OpenKernelActive r, f j.val := by
  have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : Site W ℓ ↦
    OpenAdjacent r.1 j.1) f
  simpa only [Finset.subtype_univ, Finset.sum_filter] using h.symm

theorem openKernelFullResidual_active (v : BandVector W ℓ) (B : BandMatrix W ℓ)
    (r : Site W ℓ) (j : OpenKernelActive r) :
    openKernelFullResidual v B r j.val =
      gaussianRowResidual (fun k : OpenKernelActive r ↦ v k.val) (fun k ↦ B r k.val) j := by
  let a := openKernelInput v r.1
  have hL : (∑ k, ‖a k‖^2) = ∑ k : OpenKernelActive r, ‖v k.val‖^2 := by
    change (∑ k, ‖if OpenAdjacent r.1 k.1 then v k else 0‖^2) = _
    rw [← sum_mask_openKernelActive r (fun k ↦ ‖v k‖^2)]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : OpenAdjacent r.1 k.1 <;> simp [hk]
  have hA : gaussianRowAction a (B r) =
      gaussianRowAction (fun k : OpenKernelActive r ↦ v k.val) (fun k ↦ B r k.val) := by
    unfold gaussianRowAction
    change (∑ k, a k * B r k) = ∑ k : OpenKernelActive r, v k.val * B r k.val
    rw [← sum_mask_openKernelActive r (fun k ↦ v k * B r k)]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : OpenAdjacent r.1 k.1 <;> simp [a,openKernelInput,hk]
  change gaussianRowResidual a (B r) j.val = _
  simp only [gaussianRowResidual, gaussianRowLift, Pi.sub_apply, hL, hA]
  rw [show a j.val = v j.val from ite_eq_left j.property]

theorem gaussianRowAction_openDiagonal (v : BandVector W ℓ) (z : ℂ) (r : Site W ℓ) :
    gaussianRowAction (fun j : OpenKernelActive r ↦ v j.val)
      (fun j ↦ (z • (1 : BandMatrix W ℓ)) r j.val) = z * v r := by
  unfold gaussianRowAction
  rw [Finset.sum_eq_single (openKernelDiagonalLabel r)]
  · simp [openKernelDiagonalLabel, mul_comm]
  · intro j _ hj
    have h' : r ≠ j.val := fun h ↦ hj (Subtype.ext h.symm)
    simp [h']
  · simp

/-- The retained chart rows, after subtracting the spectral shift, equal
the retained full-regression rows for the same independent Gaussian sample. -/
theorem openKernelRetainedRegression_eq_fullResidual (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ r, x r ≠ 0)
    (y : OpenKernelRetainedRows i) (t : OpenKernelActive i → ℂ) :
    (shiftedBandMatrix (assembleOpenKernelRows i (openKernelRegressedRows z i x y) t) z).submatrix
      (Subtype.val : DeletedSite i → Site W ℓ) id =
      (openKernelFullResidual (fixedKernelPinnedVector i x)
        (shiftedBandMatrix (assembleOpenKernelRows i y t) z)).submatrix
        (Subtype.val : DeletedSite i → Site W ℓ) id := by
  let v := fixedKernelPinnedVector i x
  ext r j
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases hj : OpenAdjacent r.val.1 j.1
  · let k : OpenKernelActive r.val := ⟨j,hj⟩
    let b (s : OpenKernelActive r.val) := (z • (1 : BandMatrix W ℓ)) r.val s.val
    have hRow : (fun s : OpenKernelActive r.val ↦
        shiftedBandMatrix (assembleOpenKernelRows i y t) z r.val s.val) = y r-b := by
      funext s
      simp [b, shiftedBandMatrix, assembleOpenKernelRows, s.property, r.property]
    have hReg := congrFun (openKernelRegressedRows_eq_raw z i x y r (hx r)) k
    have hS := congrFun (gaussianRowResidual_sub_eq_regressed_sub
      (fun s : OpenKernelActive r.val ↦ v s.val) (y r) b) k
    rw [show gaussianRowAction (fun s : OpenKernelActive r.val ↦ v s.val) b = z*v r.val
      from gaussianRowAction_openDiagonal v z r.val] at hS
    change _ = openKernelFullResidual v (shiftedBandMatrix (assembleOpenKernelRows i y t) z) r.val k.val
    rw [openKernelFullResidual_active, hRow, hS]
    change shiftedBandMatrix (assembleOpenKernelRows i (openKernelRegressedRows z i x y) t) z r.val j =
      gaussianRowAtAction (fun s : OpenKernelActive r.val ↦ v s.val) (z*v r.val) (y r) k - b k
    rw [← hReg]
    simp [b, k, shiftedBandMatrix, assembleOpenKernelRows,hj,r.property]
  · have hne : r.val ≠ j := fun he ↦ hj (Or.inl (congrArg Prod.fst he))
    have hz : shiftedBandMatrix (assembleOpenKernelRows i y t) z r.val j = 0 := by
      simp [shiftedBandMatrix, assembleOpenKernelRows,hj,hne]
    rw [openKernelFullResidual_off_support _ _ hz hj]
    simp [shiftedBandMatrix, assembleOpenKernelRows,hj,hne]

/-- The determinant expectation in the actual kernel formula can be
integrated over a single open Gaussian matrix under full regression. -/
theorem lintegral_openKernelRetainedMinor_eq_fullResidual (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ r, x r ≠ 0) :
    (∫⁻ t, ∫⁻ y, ENNReal.ofReal
        (‖(principalMinor (shiftedBandMatrix
          (assembleOpenKernelRows i (openKernelRegressedRows z i x y) t) z) i).det‖^2)
        ∂Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelActive r.val ↦ entryLaw W))
        ∂Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W)) =
      ∫⁻ A, ENNReal.ofReal (‖(principalMinor (openKernelFullResidual (fixedKernelPinnedVector i x)
        (shiftedBandMatrix A z)) i).det‖^2) ∂openMatrixLaw W ℓ := by
  let v := fixedKernelPinnedVector i x
  let F (A : BandMatrix W ℓ) :=
    ENNReal.ofReal (‖(principalMinor (openKernelFullResidual v (shiftedBandMatrix A z)) i).det‖^2)
  have hF : Measurable F := by
    have hR : Continuous (fun A : BandMatrix W ℓ ↦ openKernelFullResidual v (shiftedBandMatrix A z)) := by
      apply continuous_pi
      intro r
      exact (continuous_gaussianRowResidual _).comp
        ((continuous_apply r).comp (continuous_shiftedBandMatrix z))
    exact ENNReal.measurable_ofReal.comp
      (((hR.matrix_submatrix Subtype.val Subtype.val).matrix_det.norm.pow 2).measurable)
  have hK (p : OpenKernelRetainedRows i × (OpenKernelActive i → ℂ)) :
      (principalMinor (shiftedBandMatrix
          (assembleOpenKernelRows i (openKernelRegressedRows z i x p.1) p.2) z) i) =
        principalMinor (openKernelFullResidual v
          (shiftedBandMatrix (assembleOpenKernelRows i p.1 p.2) z)) i := by
    ext r s
    exact congrArg (fun M : Matrix (DeletedSite i) (Site W ℓ) ℂ ↦ M r s.val)
      (openKernelRetainedRegression_eq_fullResidual z i x hx p.1 p.2)
  change _ = ∫⁻ A, F A ∂openMatrixLaw W ℓ
  rw [openMatrixLaw_eq_map_assembleOpenKernelRows i,
    lintegral_map hF (continuous_assembleOpenKernelRows i).measurable]
  have hP : Measurable (fun p : OpenKernelRetainedRows i × (OpenKernelActive i → ℂ) ↦
      F (assembleOpenKernelRows i p.1 p.2)) := hF.comp (continuous_assembleOpenKernelRows i).measurable
  rw [lintegral_prod_symm' _ hP]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro y
  exact congrArg (fun B : Matrix (DeletedSite i) (DeletedSite i) ℂ ↦ ENNReal.ofReal (‖B.det‖^2)) (hK (y,t))

end NHBandPoisson
