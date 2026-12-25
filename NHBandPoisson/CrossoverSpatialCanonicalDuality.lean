module

public import NHBandPoisson.CrossoverArcSpatialProjectedInvariance
public import NHBandPoisson.CrossoverArcSpatialRedistribution
public import NHBandPoisson.GinibreCanonicalSchurFrame
public import NHBandPoisson.SchurFlagRingSpatialDuality

/-! The full spatial determinant separates on the canonical amplitude
frame at any flag rank. Each ordinary copy sees the spectral parameter
at its own site. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder BigOperators NNReal ENNReal

namespace NHBandPoisson

private theorem det_ginibreSpatialProjectedFlagDual_sameFrame
    {I P S : Type*} [Fintype I] [Fintype P] [Fintype S] [DecidableEq I] [DecidableEq P] {k : ℕ}
    (e : I ≃ Fin k ⊕ P) (E Λ : S → Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ)
    (U V : Matrix I P ℂ)
    (hU : (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1)
    (hV : (Matrix.fromCols Q V)ᴴ * Matrix.fromCols Q V = 1)
    (a : S → Matrix (Fin k) (Fin k) ℂ) (Z : Matrix I I ℂ) (z : Fin k → ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q V V a Z) z
      (fun i => Vᴴ * E i * V) (fun i => flagComplementCovariance (Λ i) Q V) ξ).det =
    (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q U U a Z) z
      (fun i => Uᴴ * E i * U) (fun i => flagComplementCovariance (Λ i) Q U) ξ).det := by
  obtain ⟨T, hT⟩ := exists_unitary_change_schurFlagComplement e Q U V hU hV
  rw [← hT]
  have hD : ginibreSpatialProjectedFlagMean E Λ Q (U * T.val) (U * T.val) a Z =
      T.valᴴ * ginibreSpatialProjectedFlagMean E Λ Q U U a Z * T.val := by
    simp only [ginibreSpatialProjectedFlagMean, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hE (i : S) : (U * T.val)ᴴ * E i * (U * T.val) = T.valᴴ * (Uᴴ * E i * U) * T.val := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hB (i : S) : flagComplementCovariance (Λ i) Q (U * T.val) =
      T.valᴴ * flagComplementCovariance (Λ i) Q U * T.val := by
    simp only [flagComplementCovariance, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [hD, hE, hB, det_ginibreDualityFlavorCovarianceMatrix_changeBasis]

variable {l k n m : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin k
local notation "R" => Fin k ⊕ Fin m
local notation "I" => J × F
local notation "O" => J × Fin n
local notation "P" => Fin (k * l)
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 5200000 in
theorem det_schurFlagRingSpatialGinibreDualityMatrixAt_canonical
    (d : R ≃ Site (k + n) (l + 1)) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (a : J → M) (δ : J → ℂ) (z : F → ℂ) (ξ : J × (F × F) → ℂ) :
    let Q := ginibreRingCanonicalAmplitude d u
    let U := ginibreRingCanonicalComplement d u
    let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U U a
      (Matrix.diagonal (fun i : I => -δ i.1))
    (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det =
      (ginibreDualityFlavorCovarianceMatrix H z (fun i => Uᴴ * ginibreRingAmplitudeBlock i * U)
        (fun i => flagComplementCovariance (ginibreRingAmplitudeActive i) Q U) ξ).det *
        ∏ i : J, (ginibreOrdinaryCoordinateMatrix (fun j => z j - δ i)
          (fun j => ginibreRingOrdinaryWeight j i) i ξ).det ^ n := by
  intro Q U H
  let Q₀ := schurFlagUnitaryColumns u
  let U₀ := schurFlagComplementColumns u
  let E₀ := schurFlagBlockProjection (fun r : R => (d r).1)
  let Λ₀ := schurFlagRingNormalizedProjection d
  let Z₀ := Matrix.diagonal (fun r : R => -δ (d r).1)
  let Z := Matrix.diagonal (fun i : I => -δ i.1)
  let e := ginibreRingAmplitudeLayout d
  let f : P ⊕ O ≃ Fin m := Fintype.equivOfCardEq (ginibreRingComplement_card d)
  obtain ⟨T, B, hB, hT, hBlock⟩ := exists_schurFlagRingCanonicalRotation d (Fin.castAddEmb n) Q₀ hMass
  let Q₁ := T.val * Q₀
  let U₁ := T.val * U₀
  let Q₂ := Q₁.submatrix e id
  let U₂ := U₁.submatrix e f
  have hQB (i : J) (p q : F) : Q₁ (e (.inl (i, p))) q = B i p q := by
    rw [show e (.inl (i, p)) = d.symm (i, Fin.castAdd n p) from ginibreRingAmplitudeLayout_inl d i p]
    have hi := congrFun (congrFun (hT i) (Fin.castAdd n p)) q
    change Q₁ (d.symm (i, Fin.castAdd n p)) q = _ at hi
    rw [hi, Matrix.mul_apply]
    let e₀ : F ↪ Fin (k + n) := Fin.castAddEmb n
    change (∑ j, star (flagActiveRows e₀ j (e₀ p)) * B i j q) = _
    simp only [flagActiveRows_apply, e₀.injective.eq_iff, apply_ite, star_one, star_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQ₁ : Q = Q₁.submatrix (e ∘ Sum.inl) id :=
    ginibreRingCanonicalAmplitude_eq_of_blockRoot d u _ B (fun i => ⟨(hB i).1, (hB i).2, hQB i⟩)
  have hQ₂ : Q₂ = Matrix.fromRows Q (0 : Matrix O F ℂ) := by
    rw [hQ₁]
    exact ginibreRingAmplitude_frameSupport d Q₁ B hT
  let g : F ⊕ (P ⊕ O) ≃ R := (Equiv.refl F).sumCongr f
  have hFull : Matrix.fromCols Q₂ U₂ = (T.val * u.val).submatrix e g := by
    ext r (p | p) <;> rfl
  have hGram : (Matrix.fromCols Q₂ U₂)ᴴ * Matrix.fromCols Q₂ U₂ = 1 := by
    rw [hFull, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_mul,
      Matrix.mul_assoc u.valᴴ T.valᴴ, ← Matrix.mul_assoc T.valᴴ, complexUnitary_conjTranspose_mul T,
      Matrix.one_mul, complexUnitary_conjTranspose_mul u, Matrix.submatrix_one_equiv]
  have hQ : Qᴴ * Q = 1 := by
    ext p q
    have h := congrFun (congrFun hGram (.inl p)) (.inl q)
    simpa only [hQ₂, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols,
      Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero] using h
  let e₀ := ginibreRingFramePivotLayout l k
  have hRoot := (ginibreRingFrameBlockRoot_properties d u 0 (hMass 0)).1
  have hPivot : Qᴴ.submatrix id (e₀.symm ∘ Sum.inl) = ginibreRingFrameBlockRoot d u 0 := by
    ext p q
    have hp := congrFun (congrFun hRoot.isHermitian.eq p) q
    simpa only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, Function.comp_apply, id_eq, e₀,
      ginibreRingFramePivotLayout_symm_inl, Q, ginibreRingCanonicalAmplitude] using hp
  have hGU : (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1 := by
    exact ginibreFrameComplement_frameGram e₀ Q hQ
      (hPivot ▸ (Matrix.isUnit_iff_isUnit_det _).mp hRoot.isUnit)
  let U₃ : Matrix (I ⊕ O) (P ⊕ O) ℂ := schurFlagCoordinateComplement U
  have hGram₃ : (Matrix.fromCols Q₂ U₃)ᴴ * Matrix.fromCols Q₂ U₃ = 1 := by
    rw [hQ₂]
    exact schurFlagCoordinateComplement_frameGram Q U hGU
  have hE₀ (i : J) : T.val * E₀ i * T.valᴴ = E₀ i := hBlock (fun j => if j = i then 1 else 0)
  have hΛ₀ (i : J) : T.val * Λ₀ i * T.valᴴ = Λ₀ i := by
    simp only [Λ₀, schurFlagRingNormalizedProjection_blockScalar]
    exact hBlock (ginibreRingOrdinaryWeight i)
  change (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E₀ Λ₀ Q₀ U₀ U₀ a Z₀)
    z (fun i => U₀ᴴ * E₀ i * U₀) (fun i => flagComplementCovariance (Λ₀ i) Q₀ U₀) ξ).det = _
  have hRot := ginibreSpatialProjectedFlagDual_ambientUnitary T E₀ Λ₀ Q₀ U₀ U₀ a Z₀ z ξ
  simp only [hE₀, hΛ₀, show T.val * Z₀ * T.valᴴ = Z₀ from hBlock (fun i => -δ i)] at hRot
  rw [← hRot]
  have hRe := congrArg Matrix.det (ginibreSpatialProjectedFlagDual_reindex e f E₀ Λ₀ Q₁ U₁ U₁ a Z₀ z ξ)
  rw [Matrix.det_submatrix_equiv_self] at hRe
  rw [← hRe]
  let E₂ (i : J) := (E₀ i).submatrix e e
  let Λ₂ (i : J) := (Λ₀ i).submatrix e e
  change (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E₂ Λ₂ Q₂ U₂ U₂ a
    (Z₀.submatrix e e)) z (fun i => U₂ᴴ * E₂ i * U₂)
    (fun i => flagComplementCovariance (Λ₂ i) Q₂ U₂) ξ).det = _
  rw [det_ginibreSpatialProjectedFlagDual_sameFrame (e.trans g.symm) E₂ Λ₂ Q₂ U₃ U₂ hGram₃ hGram]
  have hE (i : J) : E₂ i = Matrix.fromBlocks (ginibreRingAmplitudeBlock i) 0 0
      (Matrix.diagonal (fun p : O => if p.1 = i then 1 else 0)) :=
    ginibreRingBlockScalar_reindex d (fun j => if j = i then 1 else 0)
  have hΛ (i : J) : Λ₂ i = Matrix.fromBlocks (ginibreRingAmplitudeActive i) 0 0
      (Matrix.diagonal (fun p : O => ginibreRingOrdinaryWeight i p.1)) := by
    simp only [Λ₂, Λ₀, schurFlagRingNormalizedProjection_blockScalar]
    exact ginibreRingBlockScalar_reindex d (ginibreRingOrdinaryWeight i)
  have hZ : Z₀.submatrix e e = Matrix.fromBlocks Z 0 0 (Matrix.diagonal (fun p : O => -δ p.1)) :=
    ginibreRingBlockScalar_reindex d (fun i => -δ i)
  simp only [funext hE, funext hΛ, hZ, hQ₂, U₃]
  rw [det_ginibreSpatialProjectedFlagDual_blockOrdinary ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
    Prod.fst (fun i p => ginibreRingOrdinaryWeight i p.1) Q U U a Z (fun p : O => -δ p.1) z ξ]
  congr 1
  simpa only [sub_eq_add_neg] using
    (prod_ginibreOrdinaryCoordinateMatrix_spatialBlockPower z δ ginibreRingOrdinaryWeight ξ (n := n))

theorem integral_schurFlagRingSpatialGinibreDualityMatrixAt_eq_canonicalPolar
    (d : R ≃ Site (k + n) (l + 1)) (u : ComplexUnitary R) (hW : 0 < k + n)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (a : J → M) (δ : J → ℂ) (z : F → ℂ) :
    let W := ((k + n : ℕ) : ℝ≥0)
    let Q := ginibreRingCanonicalAmplitude d u
    let U := ginibreRingCanonicalComplement d u
    let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U U a
      (Matrix.diagonal (fun i : I => -δ i.1))
    let E (i : J) := Uᴴ * ginibreRingAmplitudeBlock i * U
    let B (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
    let ν := Measure.pi (fun _ : J => ginibreScaledWishartLaw W k k)
    let μ := Measure.pi (fun _ : J => complexUnitaryHaar F)
    (∫ ξ : J × (F × F) → ℂ, (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det
      ∂Measure.pi (fun _ : J × (F × F) => circularGaussian (2 * W)⁻¹)) =
    ∫ X : J → M, ∫ Y : J → ComplexUnitary F,
      ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) H z (fun i j => z j - δ i)
        E B ginibreRingOrdinaryWeight n (fun i => X i * (Y i).val) (fun i => (Y i).valᴴ) ∂μ ∂ν := by
  intro W Q U H E B ν μ
  have hW' : 0 < W := by
    change (0 : ℝ≥0) < ((k + n : ℕ) : ℝ≥0)
    exact_mod_cast hW
  have hFac (ξ : J × (F × F) → ℂ) :
      (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det =
      (ginibreDualityFlavorCovarianceMatrix H z E B ξ).det *
        ∏ i : J, (ginibreOrdinaryCoordinateMatrix (fun j => z j - δ i)
          (fun j => ginibreRingOrdinaryWeight j i) i ξ).det ^ n :=
    det_schurFlagRingSpatialGinibreDualityMatrixAt_canonical d u hMass a δ z ξ
  simp_rw [hFac]
  exact integral_ginibreSpatialFactoredGaussian_eq_redistributed W hW' H z (fun i j => z j - δ i)
    E B ginibreRingOrdinaryWeight n

set_option maxHeartbeats 2800000 in
theorem lintegral_ringShiftedSpectralFactorialIntensity_eq_canonicalPolar
    {N : ℕ} (hSize : (l + 1) * (k + n) = N + 1) (hRank : k + m = N + 1)
    (hW : 0 < k + n) (δ : J → ℂ) (g : (F → ℂ) → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout hSize hRank
    let q := schurFlagRingPivots d (Nat.le_add_right k n)
    let W := ((k + n : ℕ) : ℝ≥0)
    let σ := (6 * W)⁻¹
    let μ := Measure.pi (fun _ : J => complexUnitaryHaar F)
    let ν := Measure.pi (fun _ : J => ginibreScaledWishartLaw W k k)
    let ρ := (matrixLaw (k + n) (l + 1)).map (fun X : BandMatrix (k + n) (l + 1) =>
      X + Matrix.diagonal (fun i : Site (k + n) (l + 1) => δ i.1))
    (∫⁻ z, g z ∂bandSpectralFactorialIntensity ρ k 1 0) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) *
        ∫⁻ u : ComplexUnitary R, (∫⁻ z : F → ℂ, ∫⁻ v : FlagLowerEntry k → ℂ,
          let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
          let Q := ginibreRingCanonicalAmplitude d u
          let U := ginibreRingCanonicalComplement d u
          let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U U a
            (Matrix.diagonal (fun i : I => -δ i.1))
          let E (i : J) := Uᴴ * ginibreRingAmplitudeBlock i * U
          let B (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
          ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
            (schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) a *
              ENNReal.ofReal (∫ X : J → M, ∫ Y : J → ComplexUnitary F,
                ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) H z (fun i j => z j - δ i)
                  E B ginibreRingOrdinaryWeight n (fun i => X i * (Y i).val) (fun i => (Y i).valᴴ) ∂μ ∂ν).re) * g z)
          ∂complexUnitaryHaar R := by
  intro d q W σ μ ν ρ
  rw [lintegral_ringShiftedSpectralFactorialIntensity_eq_spatialFlagDuality hSize hRank hW
    (Nat.le_add_right k n) δ g hg]
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right k n)] with u hu
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro v
  dsimp only
  erw [integral_schurFlagRingSpatialGinibreDualityMatrixAt_eq_canonicalPolar d u hW hu]

end NHBandPoisson
