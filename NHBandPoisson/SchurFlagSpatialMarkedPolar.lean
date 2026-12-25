module

public import NHBandPoisson.CrossoverSpatialCanonicalDuality
public import NHBandPoisson.SchurFlagSelectedRightProfile
public import NHBandPoisson.CrossoverFullRingSpectralCounts

/-! Right block-mass tests pass through the spatial Schur coarea
formula and the same conditional Gaussian polar integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "A" => Matrix R R ℂ
local notation "M" => BandMatrix W L
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "Profile" => Fin k → Fin L → ℝ

private theorem measurable_fixedSchurComplementDetWeight (u : U) (z : Z) :
    Measurable (schurFlagUnitaryComplementDetWeight u z) := by
  let V := schurFlagComplementColumns u
  unfold schurFlagUnitaryComplementDetWeight
  apply ENNReal.measurable_ofReal.comp
  apply Finset.measurable_prod
  intro j _
  let D : A → Matrix (Fin m) (Fin m) ℂ := fun X => Vᴴ * X * V - z j • 1
  have hD : Continuous D := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).sub continuous_const
  simp only [schurFlagComplementColumns_compress]
  exact hD.matrix_det.norm.measurable.pow_const 2

private def spatialMarkedTest (g : Z × Profile → ℝ≥0∞) (p : Z × M) : ℝ≥0∞ :=
  g (p.1, fun j => adjugateRightBlockMassProfile p.2 (p.1 j))

set_option maxHeartbeats 1400000 in
private theorem measurable_spatialMarkedTest (g : Z × Profile → ℝ≥0∞) (hg : Measurable g) :
    Measurable (spatialMarkedTest (W := W) g) := by
  have hZ : Measurable (Prod.fst : Z × M → Z) := measurable_fst
  have hM : Measurable (Prod.snd : Z × M → M) := measurable_snd
  let read (j : Fin k) (p : Z × M) : M × ℂ := (p.2, p.1 j)
  have hRead (j : Fin k) : Measurable (read j) := by
    have hAt : Measurable (fun p : Z × M => p.1 j) := (measurable_pi_apply j).comp hZ
    exact hM.prodMk hAt
  let profile (p : M × ℂ) : Fin L → ℝ := adjugateRightBlockMassProfile p.1 p.2
  have hProfile : Measurable profile := measurable_adjugateRightBlockMassProfile
  have hP : Measurable (fun p : Z × M => fun j => profile (read j p)) := by
    apply Measurable.of_eval
    intro j
    change Measurable (profile ∘ read j)
    exact hProfile.comp (hRead j)
  have hPair : Measurable (fun p : Z × M => (p.1, fun j => profile (read j p))) := hZ.prodMk hP
  exact hg.comp hPair

private theorem lintegral_spatialMarkedTest (hW : 0 < W) (δ : Fin L → ℂ) (g : Z × Profile → ℝ≥0∞) :
    let B (X : M) := X + Matrix.diagonal (fun i : Site W L => δ i.1)
    (∫⁻ X : M, ∑ e : Fin k ↪ BandEigenvalueIndex W L,
      g (orderedEigenvalues (B X) ∘ e, fun j => (L : ℝ) • markedBlockMass (orderedRightLine (B X) (e j)))
        ∂matrixLaw W L) =
      ∫⁻ X : M, ∑ e : Fin k ↪ BandEigenvalueIndex W L,
        spatialMarkedTest g (orderedEigenvalues (B X) ∘ e, B X) ∂matrixLaw W L := by
  intro B
  apply lintegral_congr_ae
  filter_upwards [ae_matrixLaw_charpoly_separable_after_diagonal hW (fun i : Site W L => δ i.1)] with X hX
  apply Finset.sum_congr rfl
  intro e _
  have hProfile : (fun j => (L : ℝ) • markedBlockMass (orderedRightLine (B X) (e j))) =
      fun j => adjugateRightBlockMassProfile (B X) (orderedEigenvalues (B X) (e j)) := by
    funext j i
    let s := orderedEigenvalues (B X) (e j)
    obtain ⟨w, hw, hEig, hLine⟩ := orderedRightLine_spec hX (e j)
    have hw₀ : w ≠ 0 := by intro h; simp [h, totalMass, blockMass] at hw
    have hSimple := Polynomial.rootMultiplicity_le_one_of_separable hX s
    change _ = adjugateRightBlockMassProfile (B X) s i
    rw [adjugateRightBlockMassProfile_eq_of_simple_eigenvector (B X) s
      (orderedEigenvalues_isRoot _ _) hSimple w hw₀ hEig i, hw, div_one]
    have hLine' : orderedRightLine (B X) (e j) = lineProjector w := hLine
    simp only [Pi.smul_apply, smul_eq_mul, hLine', markedBlockMass_lineProjector]
  unfold spatialMarkedTest
  simp only [hProfile, Function.comp_apply]

set_option maxHeartbeats 4200000 in
private theorem schurFlagRingSpatialHaarWeight_adjugateProfile
    (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : U) (z : Z) (v : P) (δ : Fin L → ℂ) (g : Z × Profile → ℝ≥0∞)
    (hPivot : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let G (p : Z × M) := g (p.1, fun j => adjugateRightBlockMassProfile p.2 (p.1 j))
    let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
    schurFlagRingSpatialHaarWeight d q σ δ G u z v =
      ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
        (schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) a *
          ENNReal.ofReal (∫ ξ : Fin L × (Fin k × Fin k) → ℂ,
            (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det
              ∂Measure.pi (fun _ : Fin L × (Fin k × Fin k) => circularGaussian (2 * (W : ℝ≥0))⁻¹)).re) *
        g (z, schurFlagRightBlockMassProfile d u z v) := by
  intro σ G a
  by_cases hz : Function.Injective z
  · let S := schurFlagReindexedRingSupport d
    let μ := schurFlagRegressionSampleLaw S q σ
    let Q := schurFlagUnitaryColumns u
    let c := schurFlagRingSpatialRowTargets d Q a
    let Δ := Matrix.diagonal (fun r : R => δ (d r).1)
    let X₀ (x : SchurFlagSplitRows S q) := schurFlagSpatialRegressionMatrix S q Q c x + Δ
    let F (x : SchurFlagSplitRows S q) := schurFlagUnitaryComplementDetWeight u z (X₀ x)
    let g₀ := g (z, schurFlagRightBlockMassProfile d u z v)
    have hFact (x : SchurFlagSplitRows S q) : F x * G (z, (X₀ x).submatrix d.symm d.symm) = F x * g₀ := by
      by_cases hZero : F x = 0
      · rw [hZero, zero_mul, zero_mul]
      · have hFrame := schurFlagRingSpatialRegression_add_diagonal_mul d q Q (schurFlagUpperOfSpectral z v) δ hPivot x
        have hComp (j : Fin k) : ((schurFlagComplementColumns u)ᴴ * X₀ x * schurFlagComplementColumns u -
            z j • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0 := by
          intro h
          apply hZero
          unfold F schurFlagUnitaryComplementDetWeight
          have hin := Finset.mem_univ j
          simp only [schurFlagComplementColumns_compress]
          rw [Finset.prod_eq_zero hin (by rw [h, norm_zero, zero_pow (by decide)]), ENNReal.ofReal_zero]
        have hProfile : (fun j => adjugateRightBlockMassProfile ((X₀ x).submatrix d.symm d.symm) (z j)) =
            schurFlagRightBlockMassProfile d u z v :=
          funext fun j => adjugateRightBlockMassProfile_eq_schurFlagProfile d (X₀ x) u z v j hz hFrame (hComp j)
        change F x * g (z, _) = F x * g (z, schurFlagRightBlockMassProfile d u z v)
        rw [hProfile]
    have hX : Measurable X₀ := (continuous_id.add continuous_const).measurable.comp
      (measurable_schurFlagSpatialRegressionMatrix S q Q c)
    have hF : Measurable F := (measurable_fixedSchurComplementDetWeight u z).comp hX
    have hInner := lintegral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt d q hW u a δ z hPivot
    change ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
      (schurFlagRingSpatialConstraintDensity d q σ Q a *
        ∫⁻ x, F x * G (z, (X₀ x).submatrix d.symm d.symm) ∂μ) = _
    simp_rw [hFact]
    rw [lintegral_mul_const g₀ hF, hInner]
    simp only [g₀, mul_assoc, Q]
  · have hDet : (Matrix.vandermonde z).det = 0 := by
      by_contra h
      exact hz (Matrix.det_vandermonde_ne_zero_iff.mp h)
    simp only [schurFlagRingSpatialHaarWeight, hDet, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, zero_mul]

set_option maxHeartbeats 5200000 in
theorem lintegral_ringShiftedOrderedRightProfiles_eq_spatialFlagDuality
    {N : ℕ} (hSize : L * W = N + 1) (hRank : k + m = N + 1)
    (hW : 0 < W) (hk : k ≤ W) (δ : Fin L → ℂ) (g : Z × Profile → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout hSize hRank
    let q := schurFlagRingPivots d hk
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let B (X : M) := X + Matrix.diagonal (fun i : Site W L => δ i.1)
    (∫⁻ X : M, ∑ e : Fin k ↪ BandEigenvalueIndex W L,
      g (orderedEigenvalues (B X) ∘ e, fun j => (L : ℝ) • markedBlockMass (orderedRightLine (B X) (e j)))
        ∂matrixLaw W L) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) *
        ∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P,
          let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
          ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
            (schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) a *
              ENNReal.ofReal (∫ ξ : Fin L × (Fin k × Fin k) → ℂ,
                (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det
                ∂Measure.pi (fun _ : Fin L × (Fin k × Fin k) => circularGaussian (2 * (W : ℝ≥0))⁻¹)).re) *
            g (z, schurFlagRightBlockMassProfile d u z v))
          ∂complexUnitaryHaar R := by
  intro d q σ B
  rw [lintegral_spatialMarkedTest hW δ g]
  rw [lintegral_ringShiftedOrderedSpectrumMatrix_eq_spatialHaarSchurRegression
    hSize hRank hW hk δ (spatialMarkedTest g) (measurable_spatialMarkedTest g hg)]
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding
    (schurFlagReindexedRingSupport d) q)] with u hu
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro v
  exact schurFlagRingSpatialHaarWeight_adjugateProfile d q hW u z v δ g hu

set_option maxHeartbeats 3200000 in
theorem lintegral_ringShiftedOrderedRightProfiles_eq_canonicalPolar
    {l n N : ℕ} (hSize : (l + 1) * (k + n) = N + 1) (hRank : k + m = N + 1)
    (hW : 0 < k + n) (δ : Fin (l + 1) → ℂ)
    (g : Z × (Fin k → Fin (l + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout hSize hRank
    let q := schurFlagRingPivots d (Nat.le_add_right k n)
    let w := ((k + n : ℕ) : ℝ≥0)
    let σ := (6 * w)⁻¹
    let μ := Measure.pi (fun _ : Fin (l + 1) => complexUnitaryHaar (Fin k))
    let ν := Measure.pi (fun _ : Fin (l + 1) => ginibreScaledWishartLaw w k k)
    let B (X : BandMatrix (k + n) (l + 1)) := X + Matrix.diagonal (fun i : Site (k + n) (l + 1) => δ i.1)
    (∫⁻ X : BandMatrix (k + n) (l + 1), ∑ e : Fin k ↪ BandEigenvalueIndex (k + n) (l + 1),
      g (orderedEigenvalues (B X) ∘ e, fun j => (l + 1 : ℝ) • markedBlockMass (orderedRightLine (B X) (e j)))
        ∂matrixLaw (k + n) (l + 1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) *
        ∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P,
          let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
          let Q := ginibreRingCanonicalAmplitude d u
          let V := ginibreRingCanonicalComplement d u
          let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q V V a
            (Matrix.diagonal (fun i : Fin (l + 1) × Fin k => -δ i.1))
          let E (i : Fin (l + 1)) := Vᴴ * ginibreRingAmplitudeBlock i * V
          let C (i : Fin (l + 1)) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q V
          ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
            (schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) a *
              ENNReal.ofReal (∫ X : Fin (l + 1) → Matrix (Fin k) (Fin k) ℂ,
                ∫ Y : Fin (l + 1) → ComplexUnitary (Fin k),
                  ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) H z (fun i j => z j - δ i)
                    E C ginibreRingOrdinaryWeight n (fun i => X i * (Y i).val) (fun i => (Y i).valᴴ) ∂μ ∂ν).re) *
            g (z, schurFlagRightBlockMassProfile d u z v))
          ∂complexUnitaryHaar R := by
  intro d q w σ μ ν B
  have h := lintegral_ringShiftedOrderedRightProfiles_eq_spatialFlagDuality hSize hRank hW
    (Nat.le_add_right k n) δ g hg
  simp only [Nat.cast_succ] at h
  rw [h]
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
