module

public import NHBandPoisson.SchurFlagRingSpatialHaarCoarea
public import NHBandPoisson.ProfileIntensity

/-! The spatially shifted Schur fibre carries the prescribed eigenlines.
At distinct nodes the right block-mass profile is a continuous function
of the flag and triangular spectral matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
local notation "A" => Matrix (Fin k) (Fin k) ℂ
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "U" => ComplexUnitary R

theorem schurFlagSpatialRegressionMatrix_mul_eq_rowTargets
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (Q c : V)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r).det ≠ 0)
    (x : SchurFlagSplitRows S q) :
    schurFlagSpatialRegressionMatrix S q Q c x * Q = c := by
  funext r
  let C := schurFlagSplitConstraint S q Q r
  have hGram : (C * Cᴴ).det ≠ 0 := schurFlagSplitConstraint_gram_ne_zero S q Q r (hQ r)
  unfold schurFlagSpatialRegressionMatrix
  rw [schurFlagSplitRowsMatrix_mul]
  change C *ᵥ (x r - gaussianConstraintLift C (C *ᵥ x r) + gaussianConstraintLift C (c r)) = c r
  rw [Matrix.mulVec_add, Matrix.mulVec_sub, gaussianConstraintLift_right_inverse _ hGram,
    gaussianConstraintLift_right_inverse _ hGram, sub_self, zero_add]

theorem schurFlagRingSpatialRegression_add_diagonal_mul
    (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d)) (Q : V) (B : A)
    (δ : Fin L → ℂ)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) Q r).det ≠ 0)
    (x : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) :
    let S := schurFlagReindexedRingSupport d
    let Δ := Matrix.diagonal (fun r : R ↦ δ (d r).1)
    let c := schurFlagRingSpatialRowTargets d Q (schurFlagRingShiftedSpectralMatrices B δ)
    (schurFlagSpatialRegressionMatrix S q Q c x + Δ) * Q = Q * B := by
  intro S Δ c
  have hNeg : Matrix.diagonal (fun r : R ↦ -δ (d r).1) = -Δ :=
    (Matrix.diagonal_neg (fun r : R ↦ δ (d r).1)).symm
  have hc : c = Q * B + (-Δ) * Q := by
    unfold c
    rw [schurFlagRingSpatialRowTargets_shift, hNeg]
  rw [Matrix.add_mul, schurFlagSpatialRegressionMatrix_mul_eq_rowTargets S q Q c hQ x,
    hc, Matrix.neg_mul, neg_add_cancel_right]

def schurFlagTriangularEigenvector (z : Z) (v : P) (j : Fin k) : Fin k → ℂ :=
  (schurFlagUpperOfSpectral z v - z j • (1 : A)).adjugate.col j

private theorem schurFlagSpectralNodeMatrix_isUpperTriangular (z : Z) (v : P) (j : Fin k) :
    (schurFlagUpperOfSpectral z v - z j • (1 : A)).IsUpperTriangular := by
  intro r s hrs
  change s < r at hrs
  have hA := schurFlagUpperOfSpectral_isUpperTriangular z v hrs
  simp only [Matrix.sub_apply, Matrix.smul_apply, hA, Matrix.one_apply_ne (ne_of_gt hrs), smul_zero, sub_zero]

theorem schurFlagTriangularEigenvector_ne_zero (z : Z) (v : P) (hDistinct : Function.Injective z)
    (j : Fin k) : schurFlagTriangularEigenvector z v j ≠ 0 := by
  let B := schurFlagUpperOfSpectral z v - z j • (1 : A)
  have hB : B.IsUpperTriangular := schurFlagSpectralNodeMatrix_isUpperTriangular z v j
  have hC : (B.updateRow j (Pi.single j 1)).IsUpperTriangular := by
    intro r s hrs
    change s < r at hrs
    by_cases hr : r = j
    · subst r
      have hne : s ≠ j := ne_of_lt hrs
      simp [Matrix.updateRow_self, hne]
    · rw [Matrix.updateRow_ne hr]
      exact hB hrs
  have hDiag (i : Fin k) : (B.updateRow j (Pi.single j 1)) i i ≠ 0 := by
    by_cases hi : i = j
    · subst i
      simp
    · rw [Matrix.updateRow_ne hi]
      simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        schurFlagUpperOfSpectral_diag, smul_eq_mul, mul_one]
      exact sub_ne_zero.mpr (fun h ↦ hi (hDistinct h))
  intro h
  have hj := congrFun h j
  change B.adjugate j j = 0 at hj
  rw [Matrix.adjugate_apply, Matrix.det_of_isUpperTriangular hC] at hj
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hDiag i) hj

theorem schurFlagUpperOfSpectral_mulVec_triangularEigenvector (z : Z) (v : P) (j : Fin k) :
    schurFlagUpperOfSpectral z v *ᵥ schurFlagTriangularEigenvector z v j =
      z j • schurFlagTriangularEigenvector z v j := by
  let B := schurFlagUpperOfSpectral z v - z j • (1 : A)
  have hB : B.IsUpperTriangular := schurFlagSpectralNodeMatrix_isUpperTriangular z v j
  have hDet : B.det = 0 := by
    rw [Matrix.det_of_isUpperTriangular hB]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [B, schurFlagUpperOfSpectral_diag]
  have h : B *ᵥ schurFlagTriangularEigenvector z v j = 0 := by
    change B *ᵥ B.adjugate.col j = 0
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hDet, zero_smul,
      Matrix.zero_mulVec]
  unfold B at h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact sub_eq_zero.mp h

def schurFlagLiftedEigenvector (u : U) (z : Z) (v : P) (j : Fin k) : R → ℂ :=
  schurFlagUnitaryColumns u *ᵥ schurFlagTriangularEigenvector z v j

theorem schurFlagLiftedEigenvector_ne_zero (u : U) (z : Z) (v : P) (hDistinct : Function.Injective z)
    (j : Fin k) : schurFlagLiftedEigenvector u z v j ≠ 0 := by
  intro h
  let Q := schurFlagUnitaryColumns u
  change Q *ᵥ schurFlagTriangularEigenvector z v j = 0 at h
  have h' := congrArg (fun x : R → ℂ ↦ Qᴴ *ᵥ x) h
  rw [Matrix.mulVec_mulVec, schurFlagUnitaryColumns_gram u, Matrix.one_mulVec, Matrix.mulVec_zero] at h'
  exact schurFlagTriangularEigenvector_ne_zero z v hDistinct j h'

theorem schurFlagRingSpatialRegression_add_diagonal_mulVec_liftedEigenvector
    (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (u : U) (z : Z) (v : P) (δ : Fin L → ℂ)
    (hu : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0)
    (x : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) (j : Fin k) :
    let S := schurFlagReindexedRingSupport d
    let Q := schurFlagUnitaryColumns u
    let Δ := Matrix.diagonal (fun r : R ↦ δ (d r).1)
    let B := schurFlagUpperOfSpectral z v
    let c := schurFlagRingSpatialRowTargets d Q (schurFlagRingShiftedSpectralMatrices B δ)
    (schurFlagSpatialRegressionMatrix S q Q c x + Δ) *ᵥ schurFlagLiftedEigenvector u z v j =
      z j • schurFlagLiftedEigenvector u z v j := by
  intro S Q Δ B c
  have hMat := schurFlagRingSpatialRegression_add_diagonal_mul d q Q B δ hu x
  unfold schurFlagLiftedEigenvector
  rw [Matrix.mulVec_mulVec, hMat, ← Matrix.mulVec_mulVec]
  change Q *ᵥ (schurFlagUpperOfSpectral z v *ᵥ schurFlagTriangularEigenvector z v j) = _
  rw [schurFlagUpperOfSpectral_mulVec_triangularEigenvector, Matrix.mulVec_smul]

def schurFlagRightBlockMassProfile (d : R ≃ Site W L) (u : U) (z : Z) (v : P)
    (j : Fin k) (i : Fin L) : ℝ :=
  let e := schurFlagLiftedEigenvector u z v j
  (L : ℝ) * (∑ a : Fin W, ‖e (d.symm (i, a))‖ ^ 2) / ∑ r : R, ‖e r‖ ^ 2

theorem continuous_schurFlagLiftedEigenvector (j : Fin k) :
    Continuous (fun p : (U × Z) × P ↦ schurFlagLiftedEigenvector p.1.1 p.1.2 p.2 j) := by
  let S₀ (p : (U × Z) × P) := schurFlagUpperOfSpectral p.1.2 p.2 - p.1.2 j • (1 : A)
  have hZ : Continuous (fun p : (U × Z) × P ↦ p.1.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have hS₀ : Continuous S₀ := (continuous_schurFlagUpperOfSpectral.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).sub (hZ.smul continuous_const)
  have hVec : Continuous (fun p : (U × Z) × P ↦ (S₀ p).adjugate.col j) := by
    apply continuous_pi
    intro r
    exact hS₀.matrix_adjugate.matrix_elem r j
  have hQ : Continuous (fun p : (U × Z) × P ↦ schurFlagUnitaryColumns p.1.1) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).comp (continuous_fst.comp continuous_fst)
  exact hQ.matrix_mulVec hVec

theorem continuousOn_schurFlagRightBlockMassProfile (d : R ≃ Site W L) (j : Fin k) :
    ContinuousOn (fun p : (U × Z) × P ↦ schurFlagRightBlockMassProfile d p.1.1 p.1.2 p.2 j)
      {p | Function.Injective p.1.2} := by
  let e (p : (U × Z) × P) := schurFlagLiftedEigenvector p.1.1 p.1.2 p.2 j
  have hE (r : R) : Continuous (fun p : (U × Z) × P ↦ ‖e p r‖ ^ 2) :=
    (((continuous_apply r).comp (continuous_schurFlagLiftedEigenvector j)).norm).pow 2
  apply continuousOn_pi.mpr
  intro i
  have hn : Continuous (fun p : (U × Z) × P ↦ (L : ℝ) * ∑ a : Fin W, ‖e p (d.symm (i, a))‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun a _ ↦ hE (d.symm (i, a)))
  have hd : Continuous (fun p : (U × Z) × P ↦ ∑ r : R, ‖e p r‖ ^ 2) :=
    continuous_finsetSum _ fun r _ ↦ hE r
  refine hn.continuousOn.div hd.continuousOn fun p hp ↦ ?_
  obtain ⟨r, hr⟩ := Function.ne_iff.mp (schurFlagLiftedEigenvector_ne_zero p.1.1 p.1.2 p.2 hp j)
  have hne : e p r ≠ 0 := hr
  exact (Finset.sum_pos' (fun s _ ↦ sq_nonneg (‖e p s‖))
    ⟨r, Finset.mem_univ r, pow_pos (norm_pos_iff.mpr hne) 2⟩).ne'

theorem schurFlagRightBlockMassProfile_eq_orderedRightLine
    (d : R ≃ Site W L) (X : BandMatrix W L) (u : U) (z : Z) (v : P)
    (hSimple : X.charpoly.Separable) (hDistinct : Function.Injective z)
    (hFrame : X.submatrix d d * schurFlagUnitaryColumns u =
      schurFlagUnitaryColumns u * schurFlagUpperOfSpectral z v)
    (j : Fin k) (e : BandEigenvalueIndex W L) (hz : z j = orderedEigenvalues X e) :
    schurFlagRightBlockMassProfile d u z v j = (L : ℝ) • markedBlockMass (orderedRightLine X e) := by
  let r := schurFlagLiftedEigenvector u z v j
  let r₀ (i : Site W L) := r (d.symm i)
  have hr : r ≠ 0 := schurFlagLiftedEigenvector_ne_zero u z v hDistinct j
  have hr₀ : r₀ ≠ 0 := by
    intro h
    apply hr
    funext i
    have hi := congrFun h (d i)
    simpa only [r₀, d.symm_apply_apply, Pi.zero_apply] using hi
  have hEigen : X.submatrix d d *ᵥ r = z j • r := by
    unfold r schurFlagLiftedEigenvector
    rw [Matrix.mulVec_mulVec, hFrame, ← Matrix.mulVec_mulVec,
      schurFlagUpperOfSpectral_mulVec_triangularEigenvector, Matrix.mulVec_smul]
  have hEigen₀ : RightEigenpair X (orderedEigenvalues X e) r₀ := by
    funext i
    have hi := congrFun hEigen (d.symm i)
    let f (p : Site W L) := X i p * r₀ p
    have hsum : (∑ p : R, X i (d p) * r p) = ∑ p : Site W L, f p := by
      simpa only [f, r₀, d.symm_apply_apply] using d.sum_comp f
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, d.apply_symm_apply,
      Pi.smul_apply, smul_eq_mul, hsum, hz] at hi
    exact hi
  obtain ⟨w, hw, hEigenW, hP⟩ := orderedRightLine_spec hSimple e
  obtain ⟨c, hc⟩ := rightEigenpair_eq_smul_of_separable hSimple hr₀ hEigen₀ hEigenW
  have hScale : ‖c‖ ^ 2 * totalMass r₀ = 1 := by
    rw [← hc, totalMass_smul] at hw
    exact hw
  have hMass : totalMass r₀ = ∑ p : R, ‖r p‖ ^ 2 := by
    unfold totalMass blockMass
    calc
      _ = ∑ p : Site W L, ‖r₀ p‖ ^ 2 := (Fintype.sum_prod_type (f := fun p : Site W L ↦ ‖r₀ p‖ ^ 2)).symm
      _ = _ := d.symm.sum_comp (fun p ↦ ‖r p‖ ^ 2)
  funext i
  unfold schurFlagRightBlockMassProfile
  change (L : ℝ) * blockMass r₀ i / (∑ p : R, ‖r p‖ ^ 2) =
    (L : ℝ) * markedBlockMass (orderedRightLine X e) i
  have hblock : blockMass (c • r₀) i = ‖c‖ ^ 2 * blockMass r₀ i := by
    simp only [blockMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [← hMass, hP, markedBlockMass_lineProjector, ← hc, hblock]
  have hPositive := totalMass_pos hr₀
  apply (div_eq_iff hPositive.ne').mpr
  calc
    _ = ((L : ℝ) * blockMass r₀ i) * (‖c‖ ^ 2 * totalMass r₀) := by rw [hScale, mul_one]
    _ = _ := by ring

end NHBandPoisson
