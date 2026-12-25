module

public import NHBandPoisson.PinDiagonalDeterminant
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Analytic.Polynomial

/-! Express the row-resolvent quotient and its preimages through
polynomial determinants. -/

@[expose] public section

open scoped Matrix BigOperators Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def shiftedPolynomialMatrix (A : BandMatrix W ℓ) :
    Matrix (Site W ℓ) (Site W ℓ) ℂ[X] :=
  fun i j ↦ Polynomial.C (A i j) - if i = j then Polynomial.X else 0

noncomputable def shiftedDetPolynomial (A : BandMatrix W ℓ) : ℂ[X] :=
  (shiftedPolynomialMatrix A).det

noncomputable def rowReplacementDetPolynomial (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) : ℂ[X] :=
  ((shiftedPolynomialMatrix A).updateRow i (fun j ↦ Polynomial.C (b j))).det

theorem eval_shiftedPolynomialMatrix (A : BandMatrix W ℓ) (z : ℂ) :
    (shiftedPolynomialMatrix A).map (Polynomial.evalRingHom z)=shiftedBandMatrix A z := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j <;>
    simp [shiftedPolynomialMatrix,shiftedBandMatrix,Matrix.sub_apply,Matrix.smul_apply,h]

theorem eval_shiftedDetPolynomial (A : BandMatrix W ℓ) (z : ℂ) :
    (shiftedDetPolynomial A).eval z=(shiftedBandMatrix A z).det := by
  unfold shiftedDetPolynomial
  change Polynomial.evalRingHom z (shiftedPolynomialMatrix A).det=_
  rw [RingHom.map_det]
  exact congrArg Matrix.det (eval_shiftedPolynomialMatrix A z)

theorem eval_rowReplacementDetPolynomial (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (z : ℂ) :
    (rowReplacementDetPolynomial A i b).eval z=((shiftedBandMatrix A z).updateRow i b).det := by
  unfold rowReplacementDetPolynomial
  change Polynomial.evalRingHom z ((shiftedPolynomialMatrix A).updateRow i _).det=_
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro r j
  change (Polynomial.evalRingHom z)
    (((shiftedPolynomialMatrix A).updateRow i (fun j ↦ Polynomial.C (b j))) r j) = _
  by_cases h : r=i
  · subst r
    simp
  · rw [Matrix.updateRow_ne h,Matrix.updateRow_ne h]
    exact congrFun (congrFun (eval_shiftedPolynomialMatrix A z) r) j

theorem det_updateRow_eq_resolventFactor (M : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (h : M.det≠0) :
    (M.updateRow i b).det=(b ᵥ*M⁻¹) i*M.det := by
  let q := b ᵥ* M⁻¹
  have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hQ : q ᵥ* M=b := by
    unfold q
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hUnit,Matrix.vecMul_one]
  have hRows : (∑ k, q k • M k)=b := by
    funext j
    rw [Finset.sum_apply]
    exact congrFun hQ j
  have h' := Matrix.det_updateRow_sum M i q
  rwa [hRows,smul_eq_mul] at h'

noncomputable def rowResolventQuotient (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (z : ℂ) : ℂ :=
  (rowReplacementDetPolynomial A i b).eval z/(shiftedDetPolynomial A).eval z

theorem meromorphic_rowResolventQuotient (A : BandMatrix W ℓ) (i : Site W ℓ) (b : BandVector W ℓ) :
    Meromorphic (rowResolventQuotient A i b) := by
  intro z
  have hNum := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (rowReplacementDetPolynomial A i b)
    z (Set.mem_univ z)
  have hDen := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (shiftedDetPolynomial A)
    z (Set.mem_univ z)
  exact hNum.meromorphicAt.div hDen.meromorphicAt

theorem rowResolventQuotient_eq_resolventColumn (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (z : ℂ) (h : (shiftedBandMatrix A z).det≠0) :
    rowResolventQuotient A i b z=(b ᵥ*(shiftedBandMatrix A z)⁻¹) i := by
  unfold rowResolventQuotient
  rw [eval_rowReplacementDetPolynomial,eval_shiftedDetPolynomial,det_updateRow_eq_resolventFactor _ _ _ h,
    mul_div_cancel_right₀ _ h]

noncomputable def rowResolventPencil (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (z : ℂ) : ℂ[X] :=
  Polynomial.C ((rowReplacementDetPolynomial A i b).eval z)*shiftedDetPolynomial A-
    Polynomial.C ((shiftedDetPolynomial A).eval z)*rowReplacementDetPolynomial A i b

theorem rowResolventPencil_isRoot (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (z : ℂ) :
    (rowResolventPencil A i b z).IsRoot z := by
  unfold Polynomial.IsRoot rowResolventPencil
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
  ring

theorem rowResolventPencil_isRoot_iff_quotient_eq (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (z w : ℂ) (hz : (shiftedDetPolynomial A).eval z≠0)
    (hw : (shiftedDetPolynomial A).eval w≠0) :
    (rowResolventPencil A i b z).IsRoot w ↔ rowResolventQuotient A i b w=rowResolventQuotient A i b z := by
  unfold Polynomial.IsRoot rowResolventPencil rowResolventQuotient
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,sub_eq_zero]
  rw [div_eq_div_iff hw hz]
  exact ⟨fun h ↦ (mul_comm _ _).trans h.symm, fun h ↦ h.symm.trans (mul_comm _ _)⟩


/-- The row replacement shares the pinned minor of the original determinant. -/
theorem eval_rowReplacementDetPolynomial_eq_pinAction (A : BandMatrix W ℓ)
    (i : Site W ℓ) (b : BandVector W ℓ) (z : ℂ)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    (rowReplacementDetPolynomial A i b).eval z =
      dotProduct b (pinnedRowCandidate A z i) *
        (principalMinor (shiftedBandMatrix A z) i).det := by
  let B := A.updateRow i (b + z • Pi.single i 1)
  have hShift : shiftedBandMatrix B z = (shiftedBandMatrix A z).updateRow i b := by
    ext j k
    by_cases hj : j = i
    · subst j
      by_cases hk : i = k <;>
        simp [B, shiftedBandMatrix, Matrix.sub_apply, Matrix.smul_apply, hk]
    · simp [B, shiftedBandMatrix, Matrix.sub_apply, hj]
  have hMinor : principalMinor (shiftedBandMatrix B z) i =
      principalMinor (shiftedBandMatrix A z) i := by
    rw [hShift]
    ext j k
    exact congrFun (Matrix.updateRow_ne j.property) k.val
  have hCand : pinnedRowCandidate B z i = pinnedRowCandidate A z i :=
    pinnedRowCandidate_eq_of_exterior_eq z i (fun j hj k ↦ congrFun (Matrix.updateRow_ne hj) k)
  have hRes : pinnedRowResidual B z i = dotProduct b (pinnedRowCandidate A z i) := by
    rw [pinnedRowResidual, hCand, hShift]
    simp [Matrix.mulVec]
  rw [eval_rowReplacementDetPolynomial, ← hShift,
    det_shiftedBandMatrix_eq_residual_mul_minor B z i (hMinor ▸ hB), hRes, hMinor]

/-- Dividing the evaluated pencil by the two principal minors yields the
cross product of the two scalar row charts. -/
theorem eval_rowResolventPencil_eq_pinCrossProduct (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (z w : ℂ)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hw : (principalMinor (shiftedBandMatrix A w) i).det ≠ 0) :
    (rowResolventPencil A i b z).eval w =
      (dotProduct b (pinnedRowCandidate A z i) * pinnedRowResidual A w i -
        pinnedRowResidual A z i * dotProduct b (pinnedRowCandidate A w i)) *
        ((principalMinor (shiftedBandMatrix A z) i).det *
          (principalMinor (shiftedBandMatrix A w) i).det) := by
  simp only [rowResolventPencil, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    eval_rowReplacementDetPolynomial_eq_pinAction A i b _ hz,
    eval_rowReplacementDetPolynomial_eq_pinAction A i b _ hw, eval_shiftedDetPolynomial,
    det_shiftedBandMatrix_eq_residual_mul_minor A _ i hz,
    det_shiftedBandMatrix_eq_residual_mul_minor A _ i hw]
  ring

end NHBandPoisson
