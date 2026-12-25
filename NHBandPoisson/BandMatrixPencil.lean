module

public import NHBandPoisson.ResolventRowPencil
public import NHBandPoisson.GaussianPencilDisintegration
public import NHBandPoisson.ConditionalRowMoment

/-! Identify the sampled scalar pencil with the spectral determinant row
of the actual Gaussian band matrix. -/

@[expose] public section

open scoped Matrix BigOperators Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

/-- Place the coordinates of a Gaussian row at its supported columns. -/
noncomputable def embeddedGaussianRow (e : J ↪ Site W ℓ) (x : J → ℂ) : BandVector W ℓ :=
  ∑ j, x j • Pi.single (e j) 1

private noncomputable def detRowUpdateLinear (M : BandMatrix W ℓ) (i : Site W ℓ) :
    BandVector W ℓ →ₗ[ℂ] ℂ where
  toFun b := (M.updateRow i b).det
  map_add' b c := Matrix.det_updateRow_add M i b c
  map_smul' c b := Matrix.det_updateRow_smul M i c b

/-- Coefficients of the determinant as a linear function of the supported
entries in the replaced row. -/
noncomputable def rowDetCoefficient (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (w : ℂ) (j : J) : ℂ :=
  (rowReplacementDetPolynomial A i (Pi.single (e j) 1)).eval w

theorem analyticOnNhd_rowDetCoefficient (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (j : J) : AnalyticOnNhd ℂ (fun w ↦ rowDetCoefficient A i e w j) Set.univ :=
  AnalyticOnNhd.eval_polynomial _

theorem eval_rowReplacementDetPolynomial_embeddedGaussianRow (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (x : J → ℂ) (w : ℂ) :
    (rowReplacementDetPolynomial A i (embeddedGaussianRow e x)).eval w =
      gaussianRowAction (rowDetCoefficient A i e w) x := by
  rw [eval_rowReplacementDetPolynomial]
  let L := detRowUpdateLinear (shiftedBandMatrix A w) i
  change L (∑ j, x j • Pi.single (e j) 1) = _
  rw [map_sum]
  unfold gaussianRowAction
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change x j * ((shiftedBandMatrix A w).updateRow i (Pi.single (e j) 1)).det =
    rowDetCoefficient A i e w j * x j
  rw [rowDetCoefficient, eval_rowReplacementDetPolynomial, mul_comm]

theorem eval_shiftedDetPolynomial_addGaussianRow (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (x : J → ℂ) (w : ℂ) :
    (shiftedDetPolynomial (addGaussianRow A i e x)).eval w =
      gaussianRowAction (rowDetCoefficient A i e w) x + (shiftedDetPolynomial A).eval w := by
  let M := shiftedBandMatrix A w
  have hShift : shiftedBandMatrix (addGaussianRow A i e x) w =
      M.updateRow i (embeddedGaussianRow e x + M i) := by
    ext j k
    by_cases hj : j = i
    · subst j
      have hEntry (l : J) : Matrix.single i (e l) (x l) i k =
          x l * (Pi.single (e l) 1 : BandVector W ℓ) k := by
        by_cases hk : k = e l <;> simp [Matrix.single_apply, Pi.single_apply, hk, eq_comm]
      simp only [shiftedBandMatrix, addGaussianRow, Matrix.sub_apply, Matrix.add_apply, M,
        Matrix.updateRow_self, Pi.add_apply, embeddedGaussianRow, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, hEntry]
      ring
    · have h := addGaussianRow_off_pin A i e x hj k
      change addGaussianRow A i e x j k - (w • (1 : BandMatrix W ℓ)) j k = _
      rw [h, Matrix.updateRow_ne hj]
      rfl
  rw [eval_shiftedDetPolynomial, hShift, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    ← eval_rowReplacementDetPolynomial, eval_rowReplacementDetPolynomial_embeddedGaussianRow,
    eval_shiftedDetPolynomial]

theorem rowReplacementDetPolynomial_addGaussianRow (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (x : J → ℂ) (b : BandVector W ℓ) :
    rowReplacementDetPolynomial (addGaussianRow A i e x) i b = rowReplacementDetPolynomial A i b := by
  unfold rowReplacementDetPolynomial
  congr 1
  ext j k
  by_cases hj : j = i
  · subst j
    simp
  · rw [Matrix.updateRow_ne hj, Matrix.updateRow_ne hj]
    simp only [shiftedPolynomialMatrix, addGaussianRow_off_pin A i e x hj k]

/-- The row determinant with the coefficient of the frozen exterior
spectral shift allowed to vary. -/
noncomputable def bandPencilValue (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (c : ℂ) (x : J → ℂ) (w : ℂ) : ℂ :=
  gaussianRowAction (rowDetCoefficient A i e w) x + c * (shiftedDetPolynomial A).eval w

@[simp] theorem bandPencilValue_one (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) (w : ℂ) :
    bandPencilValue A i e 1 x w =
      (shiftedBandMatrix (addGaussianRow A i e x) w).det := by
  rw [bandPencilValue, one_mul, ← eval_shiftedDetPolynomial_addGaussianRow, eval_shiftedDetPolynomial]


/-- The determinant row coefficients are the scalar pinned kernel multiplied
by the principal minor on its nonsingular set. -/
theorem rowDetCoefficient_eq_pinCandidate_mul_minor (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (z : ℂ)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) (j : J) :
    rowDetCoefficient A i e z j =
      pinnedRowCandidate A z i (e j) * (principalMinor (shiftedBandMatrix A z) i).det := by
  rw [rowDetCoefficient, eval_rowReplacementDetPolynomial_eq_pinAction A i _ z hz,
    single_dotProduct, one_mul]

set_option maxHeartbeats 850000 in
/-- The normalized pencil sampled from two supported rows agrees with the
row-resolvent cross product, up to its frozen scalar. -/
theorem eval_rowResolventPencil_eq_sampledBandPencil (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x y : J → ℂ) (z w : ℂ) (hA : ∀ j, A i j = 0)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hN : gaussianRowAction (fun j ↦ pinnedRowCandidate A z i (e j)) x - z ≠ 0 ∨
      gaussianRowAction (fun j ↦ pinnedRowCandidate A z i (e j)) y ≠ 0) :
    let a (j : J) := pinnedRowCandidate A z i (e j)
    let p := gaussianPencilRow a z (x,y)
    (rowResolventPencil (addGaussianRow A i e x) i (embeddedGaussianRow e y) z).eval w =
      ((principalMinor (shiftedBandMatrix A z) i).det *
        (pencilRowNorm (gaussianRowAction a x-z) (gaussianRowAction a y) : ℂ)) *
        bandPencilValue A i e p.1 p.2 w := by
  intro a p
  let X := addGaussianRow A i e x
  let B := (principalMinor (shiftedBandMatrix A z) i).det
  let f := gaussianRowAction a x-z
  let g := gaussianRowAction a y
  let n : ℂ := (pencilRowNorm f g : ℂ)
  have hn : n ≠ 0 := Complex.ofReal_ne_zero.mpr (pencilRowNorm_pos hN).ne'
  have hMinor : principalMinor (shiftedBandMatrix X z) i =
      principalMinor (shiftedBandMatrix A z) i := shiftedPrincipalMinor_addGaussianRow A z i e x
  have hz' : (principalMinor (shiftedBandMatrix X z) i).det ≠ 0 := hMinor ▸ hz
  have hAZ : pinnedRowResidual A z i = -z := by
    rw [pinnedRowResidual_eq_action_sub]
    simp [Matrix.mulVec, dotProduct, hA]
  have hf : (shiftedDetPolynomial X).eval z = f * B := by
    rw [eval_shiftedDetPolynomial, det_shiftedBandMatrix_eq_residual_mul_minor X z i hz', hMinor]
    change pinnedRowResidual (addGaussianRow A i e x) z i * B = f * B
    rw [pinnedRowResidual_addGaussianRow, hAZ]
    simp [f,a,sub_eq_add_neg]
  have hg (v : ℂ) :
      (rowReplacementDetPolynomial X i (embeddedGaussianRow e y)).eval v =
        gaussianRowAction (rowDetCoefficient A i e v) y := by
    unfold X
    rw [rowReplacementDetPolynomial_addGaussianRow, eval_rowReplacementDetPolynomial_embeddedGaussianRow]
  have hgZ : (rowReplacementDetPolynomial X i (embeddedGaussianRow e y)).eval z = g * B := by
    rw [hg]
    change (∑ j, rowDetCoefficient A i e z j * y j) = (∑ j, a j * y j) * B
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [rowDetCoefficient_eq_pinCandidate_mul_minor A i e z hz]
    change a j * B * y j = a j * y j * B
    ring
  have hp : p = (g/n,(g/n) • x + ((-f)/n) • y) := rfl
  change (rowResolventPencil X i (embeddedGaussianRow e y) z).eval w =
    B*n*bandPencilValue A i e p.1 p.2 w
  simp only [rowResolventPencil, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    hf, hgZ, hg w, hp, bandPencilValue, gaussianRowAction_add, gaussianRowAction_smul]
  rw [show (shiftedDetPolynomial X).eval w =
      gaussianRowAction (rowDetCoefficient A i e w) x + (shiftedDetPolynomial A).eval w from
    eval_shiftedDetPolynomial_addGaussianRow A i e x w]
  field_simp
  ring

end NHBandPoisson
