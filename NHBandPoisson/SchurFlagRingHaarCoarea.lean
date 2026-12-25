module

public import NHBandPoisson.SchurFlagHaarTransfer
public import NHBandPoisson.SchurFlagHaarRank
public import NHBandPoisson.SchurFlagRegressionConstraint
public import NHBandPoisson.SchurFlagComplementBasis

/-! The periodic band factorial intensity in orthonormal Schur flag
coordinates, with the normalized Haar flag law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m
local notation "F" => SchurFlagFrameCoords k m
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "V" => Matrix R (Fin k) ℂ

def schurFlagHaarRegressedWeight
    (S : R → R → Prop) [DecidableRel S] (q : SchurFlagSupportedPivots (k := k) S)
    (σ : ℝ≥0) (U : ComplexUnitary R) (z : Z) (v : P) : ℝ≥0∞ :=
  let Q := schurFlagUnitaryColumns U
  let A := schurFlagUpperOfSpectral z v
  ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
    (schurFlagRowConstraintDensity S q σ Q A *
      ∫⁻ y, schurFlagUnitaryComplementDetWeight U z (schurFlagSplitRowsMatrix S q y)
        ∂schurFlagRowRegression S q (σ := σ) Q A)

set_option maxHeartbeats 3000000 in
/-- A flag-invariant frame test passes from affine coordinates to Haar
regression along with the eigenvalue test. -/
theorem lintegral_affineSchurRegression_eq_haar_of_invariant
    (S : R → R → Prop) [DecidableRel S] (q : SchurFlagSupportedPivots (k:=k) S)
    (hW : 0 < W) (g : V × Z → ℝ≥0∞) (hg : Measurable g)
    (hInv : ∀ (X : V) (T : Matrix (Fin k) (Fin k) ℂ), T.IsUpperTriangular →
      T.det ≠ 0 → ∀ z, g (X*T,z)=g (X,z)) :
    let a := schurFlagSupportedPivotEmbedding S q
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    (∫⁻ x : E in schurFlagFramePivotRankSet a,
      schurFlagAffineRegressedWeight S q σ x * g (schurFlagLocalFrame x,schurFlagChartEigenvalues x)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) *
        ∫⁻ U, (∫⁻ z : Z, ∫⁻ v : P,
          schurFlagHaarRegressedWeight S q σ U z v * g (schurFlagUnitaryColumns U,z))
          ∂complexUnitaryHaar R := by
  intro a σ
  let s := schurFlagFramePivotRankSet a
  let e := schurFlagSpectralCoordinateSplit k m
  let G (x : E) := g (schurFlagLocalFrame x,schurFlagChartEigenvalues x)
  let Lf := schurFlagAffineRegressedWeight S q σ
  let H (p : F × (Z × P)) := s.indicator Lf (e.symm p) * G (e.symm p)
  let K (U : ComplexUnitary R) (z : Z) (v : P) :=
    schurFlagHaarRegressedWeight S q σ U z v * g (schurFlagUnitaryColumns U,z)
  have hG : Measurable G := hg.comp
    (continuous_schurFlagLocalFrame.measurable.prodMk measurable_schurFlagChartEigenvalues)
  have hH : Measurable H :=
    ((measurable_schurFlagAffineRegressedWeight_indicator S q hW).comp e.symm.measurable).mul
      (hG.comp e.symm.measurable)
  have ha : (∫⁻ x in s, Lf x * G x) = ∫⁻ p : F × (Z × P), H p := by
    rw [← lintegral_indicator (measurableSet_schurFlagFramePivotRankSet a)]
    have he := (volume_preserving_schurFlagSpectralCoordinateSplit (k := k) (m := m)).lintegral_comp hH
    refine (lintegral_congr ?_).trans he
    intro x
    change s.indicator (fun x ↦ Lf x * G x) x = s.indicator Lf (e.symm (e x)) * G (e.symm (e x))
    rw [e.symm_apply_apply]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,zero_mul]
  refine ha.trans ?_
  apply lintegral_schurFlagHaarTransfer H hH K
  filter_upwards [ae_haarFlag_mem_schurFlagGaussianFrameRange (k := k) (m := m),
    ae_haarFlag_rowPivots_ne_zero a] with U hLead hPivot
  let Q := schurFlagUnitaryColumns U
  let T := flagBasisNormalizer Q
  let u := schurFlagHaarReadout Q
  have hT : T.IsUpperTriangular := flagBasisNormalizer_isUpperTriangular Q
  have hDet : T.det ≠ 0 := flagBasisNormalizer_det_ne_zero Q hLead
  have hU : Q*T = schurFlagFrameOfCoords u := by
    have hu : u = schurFlagFrameCoords (flagBasisChartCoordinates Q) := by
      change schurFlagHaarReadout Q = _
      unfold schurFlagHaarReadout
      rw [ite_eq_left hLead]
    rw [hu,← schurFlagLocalFrame_eq_ofCoords,schurFlagLocalFrame_flagBasisChartCoordinates Q hLead]
  refine ⟨T,hT,hDet,hU,?_⟩
  intro z v
  let x := e.symm (u,(z,v))
  let A := schurFlagUpperOfSpectral z v
  let B := schurFlagUpperOfSpectral z (schurFlagSpectralBasisChange T z v)
  let J := ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2)
  let S₀ := ENNReal.ofReal (‖T.det‖ ^ (2*(k+m)))
  have hx₀ : e x = (u,(z,v)) := e.apply_symm_apply _
  have hF : schurFlagLocalFrame x = Q*T := by
    rw [schurFlagLocalFrame_eq_ofCoords,← schurFlagSpectralCoordinateSplit_fst,
      show schurFlagSpectralCoordinateSplit k m x = (u,(z,v)) from hx₀]
    exact hU.symm
  have hA : schurFlagUpperDirection k m x = A := by
    rw [schurFlagUpperDirection_spectral x,show schurFlagSpectralCoordinateSplit k m x = (u,(z,v)) from hx₀]
  have hZ : schurFlagChartEigenvalues x = z := by
    funext j
    change schurFlagUpperDirection k m x j j = z j
    rw [hA]
    exact schurFlagUpperOfSpectral_diag z v j
  have hB : B = (T*A)*T⁻¹ := schurFlagUpperOfSpectral_basisChange T hT hDet z v
  have hx : x ∈ s := by
    change ∀ r, (schurFlagRowPivotBlock a (schurFlagLocalFrame x) r).det ≠ 0
    intro r
    rw [hF,schurFlagRowPivotBlock_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hDet (hPivot r)
  have hD : schurFlagRowConstraintDensity S q σ (schurFlagLocalFrame x) (schurFlagUpperDirection k m x) =
      S₀⁻¹ * schurFlagRowConstraintDensity S q σ Q B := by
    rw [hF,hA,hB]
    exact schurFlagRowConstraintDensity_mul S q σ Q A T hDet hPivot
  have hR : schurFlagRowRegression S q (σ := σ) (schurFlagLocalFrame x) (schurFlagUpperDirection k m x) =
      schurFlagRowRegression S q (σ := σ) Q B := by
    rw [hF,hA,hB]
    exact schurFlagRowRegression_mul S q σ Q A T hDet hPivot
  have hI : (∫⁻ y, schurFlagComplementDetWeight x (schurFlagSplitRowsMatrix S q y)
      ∂schurFlagRowRegression S q (σ := σ) (schurFlagLocalFrame x) (schurFlagUpperDirection k m x)) =
      ∫⁻ y, schurFlagUnitaryComplementDetWeight U z (schurFlagSplitRowsMatrix S q y)
        ∂schurFlagRowRegression S q (σ := σ) Q B := by
    rw [hR]
    apply lintegral_congr_ae
    filter_upwards [ae_schurFlagRowRegression_constraints S q σ Q B hPivot] with y hy
    rw [← hZ]
    apply schurFlagComplementDetWeight_eq_unitary x U T (isUnit_iff_ne_zero.mpr hDet) hF.symm
    rw [hA,← hB]
    exact hy
  change s.indicator Lf x * G x = S₀⁻¹ * K U z (schurFlagSpectralBasisChange T z v)
  rw [indicator_of_mem hx]
  unfold Lf G K schurFlagAffineRegressedWeight schurFlagHaarRegressedWeight
  rw [hD,hI,hZ,hF,hInv Q T hT hDet]
  let ρ := schurFlagRowConstraintDensity S q σ Q B
  let I := ∫⁻ y, schurFlagUnitaryComplementDetWeight U z (schurFlagSplitRowsMatrix S q y)
    ∂schurFlagRowRegression S q (σ := σ) Q B
  change J * (S₀⁻¹ * ρ * I) * g (Q,z) = S₀⁻¹ * (J * (ρ * I) * g (Q,z))
  ac_rfl

def schurFlagHaarRegressedMatrixWeight
    (S : R → R → Prop) [DecidableRel S] (q : SchurFlagSupportedPivots (k := k) S)
    (σ : ℝ≥0) (g : (V × Z) × Matrix R R ℂ → ℝ≥0∞) (U : ComplexUnitary R) (z : Z) (v : P) :
    ℝ≥0∞ :=
  let Q := schurFlagUnitaryColumns U
  let A := schurFlagUpperOfSpectral z v
  ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
    (schurFlagRowConstraintDensity S q σ Q A *
      ∫⁻ y, schurFlagUnitaryComplementDetWeight U z (schurFlagSplitRowsMatrix S q y) *
        g ((Q,z),schurFlagSplitRowsMatrix S q y)
        ∂schurFlagRowRegression S q (σ := σ) Q A)

set_option maxHeartbeats 3000000 in
/-- A flag-invariant test of the frame, eigenvalues and matrix passes
from affine coordinates to Haar regression. -/
theorem lintegral_affineSchurMatrixRegression_eq_haar_of_invariant
    (S : R → R → Prop) [DecidableRel S] (q : SchurFlagSupportedPivots (k:=k) S)
    (hW : 0 < W) (g : (V × Z) × Matrix R R ℂ → ℝ≥0∞) (hg : Measurable g)
    (hInv : ∀ (X : V) (T : Matrix (Fin k) (Fin k) ℂ), T.IsUpperTriangular →
      T.det ≠ 0 → ∀ z A, g ((X*T,z),A)=g ((X,z),A)) :
    let a := schurFlagSupportedPivotEmbedding S q
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    (∫⁻ x : E in schurFlagFramePivotRankSet a,
      schurFlagAffineRegressedMatrixWeight S q σ
        (fun p ↦ g ((schurFlagLocalFrame p.1,schurFlagChartEigenvalues p.1),p.2)) x) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) *
        ∫⁻ U, (∫⁻ z : Z, ∫⁻ v : P,
          schurFlagHaarRegressedMatrixWeight S q σ g U z v)
          ∂complexUnitaryHaar R := by
  intro a σ
  let s := schurFlagFramePivotRankSet a
  let e := schurFlagSpectralCoordinateSplit k m
  let G (p : E × Matrix R R ℂ) := g ((schurFlagLocalFrame p.1,schurFlagChartEigenvalues p.1),p.2)
  let Lf := schurFlagAffineRegressedMatrixWeight S q σ G
  let H (p : F × (Z × P)) := s.indicator Lf (e.symm p)
  let K := schurFlagHaarRegressedMatrixWeight S q σ g
  have hG : Measurable G := hg.comp
    (((continuous_schurFlagLocalFrame.measurable.prodMk measurable_schurFlagChartEigenvalues).comp
      measurable_fst).prodMk measurable_snd)
  have hH : Measurable H :=
    (measurable_schurFlagAffineRegressedMatrixWeight_indicator S q hW G hG).comp e.symm.measurable
  have ha : (∫⁻ x in s, Lf x) = ∫⁻ p : F × (Z × P), H p := by
    rw [← lintegral_indicator (measurableSet_schurFlagFramePivotRankSet a)]
    have he := (volume_preserving_schurFlagSpectralCoordinateSplit (k := k) (m := m)).lintegral_comp hH
    refine (lintegral_congr ?_).trans he
    intro x
    change s.indicator Lf x=s.indicator Lf (e.symm (e x))
    rw [e.symm_apply_apply]
  refine ha.trans ?_
  apply lintegral_schurFlagHaarTransfer H hH K
  filter_upwards [ae_haarFlag_mem_schurFlagGaussianFrameRange (k := k) (m := m),
    ae_haarFlag_rowPivots_ne_zero a] with U hLead hPivot
  let Q := schurFlagUnitaryColumns U
  let T := flagBasisNormalizer Q
  let u := schurFlagHaarReadout Q
  have hT : T.IsUpperTriangular := flagBasisNormalizer_isUpperTriangular Q
  have hDet : T.det ≠ 0 := flagBasisNormalizer_det_ne_zero Q hLead
  have hU : Q*T = schurFlagFrameOfCoords u := by
    have hu : u = schurFlagFrameCoords (flagBasisChartCoordinates Q) := by
      change schurFlagHaarReadout Q = _
      unfold schurFlagHaarReadout
      rw [ite_eq_left hLead]
    rw [hu,← schurFlagLocalFrame_eq_ofCoords,schurFlagLocalFrame_flagBasisChartCoordinates Q hLead]
  refine ⟨T,hT,hDet,hU,?_⟩
  intro z v
  let x := e.symm (u,(z,v))
  let A := schurFlagUpperOfSpectral z v
  let B := schurFlagUpperOfSpectral z (schurFlagSpectralBasisChange T z v)
  let J := ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2)
  let S₀ := ENNReal.ofReal (‖T.det‖ ^ (2*(k+m)))
  have hx₀ : e x = (u,(z,v)) := e.apply_symm_apply _
  have hF : schurFlagLocalFrame x = Q*T := by
    rw [schurFlagLocalFrame_eq_ofCoords,← schurFlagSpectralCoordinateSplit_fst,
      show schurFlagSpectralCoordinateSplit k m x = (u,(z,v)) from hx₀]
    exact hU.symm
  have hA : schurFlagUpperDirection k m x = A := by
    rw [schurFlagUpperDirection_spectral x,show schurFlagSpectralCoordinateSplit k m x = (u,(z,v)) from hx₀]
  have hZ : schurFlagChartEigenvalues x = z := by
    funext j
    change schurFlagUpperDirection k m x j j = z j
    rw [hA]
    exact schurFlagUpperOfSpectral_diag z v j
  have hB : B = (T*A)*T⁻¹ := schurFlagUpperOfSpectral_basisChange T hT hDet z v
  have hx : x ∈ s := by
    change ∀ r, (schurFlagRowPivotBlock a (schurFlagLocalFrame x) r).det ≠ 0
    intro r
    rw [hF,schurFlagRowPivotBlock_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hDet (hPivot r)
  have hD : schurFlagRowConstraintDensity S q σ (schurFlagLocalFrame x) (schurFlagUpperDirection k m x) =
      S₀⁻¹ * schurFlagRowConstraintDensity S q σ Q B := by
    rw [hF,hA,hB]
    exact schurFlagRowConstraintDensity_mul S q σ Q A T hDet hPivot
  have hR : schurFlagRowRegression S q (σ := σ) (schurFlagLocalFrame x) (schurFlagUpperDirection k m x) =
      schurFlagRowRegression S q (σ := σ) Q B := by
    rw [hF,hA,hB]
    exact schurFlagRowRegression_mul S q σ Q A T hDet hPivot
  let X := schurFlagSplitRowsMatrix S q
  have hI : (∫⁻ y, schurFlagComplementDetWeight x (X y) * G (x,X y)
      ∂schurFlagRowRegression S q (σ := σ) (schurFlagLocalFrame x) (schurFlagUpperDirection k m x)) =
      ∫⁻ y, schurFlagUnitaryComplementDetWeight U z (X y) * g ((Q,z),X y)
        ∂schurFlagRowRegression S q (σ := σ) Q B := by
    rw [hR]
    apply lintegral_congr_ae
    filter_upwards [ae_schurFlagRowRegression_constraints S q σ Q B hPivot] with y hy
    have hWt : schurFlagComplementDetWeight x (X y)=schurFlagUnitaryComplementDetWeight U z (X y) := by
      rw [← hZ]
      apply schurFlagComplementDetWeight_eq_unitary x U T (isUnit_iff_ne_zero.mpr hDet) hF.symm
      rw [hA,← hB]
      exact hy
    rw [hWt]
    unfold G
    rw [hZ,hF,hInv Q T hT hDet]
  change s.indicator Lf x = S₀⁻¹ * K U z (schurFlagSpectralBasisChange T z v)
  rw [indicator_of_mem hx]
  unfold Lf K schurFlagAffineRegressedMatrixWeight schurFlagHaarRegressedMatrixWeight
  rw [hD,hI,hZ]
  let ρ := schurFlagRowConstraintDensity S q σ Q B
  let T₀ := ∫⁻ y,schurFlagUnitaryComplementDetWeight U z (X y)*g ((Q,z),X y)
    ∂schurFlagRowRegression S q (σ:=σ) Q B
  change J*(S₀⁻¹*ρ*T₀)=S₀⁻¹*(J*(ρ*T₀))
  ac_rfl

/-- The Schur flag coarea formula for the actual Gaussian band factorial
intensity, expressed with independent Gaussian row regression under Haar. -/
theorem lintegral_bandSpectralFactorialIntensity_eq_haarSchurRegression
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W)
    (g : Z → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d hk
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    (∫⁻ z, g z ∂bandSpectralFactorialIntensity (matrixLaw W L) k 1 0) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) *
        ∫⁻ U, (∫⁻ z : Z, ∫⁻ v : P, schurFlagHaarRegressedWeight S q σ U z v * g z)
          ∂complexUnitaryHaar R := by
  intro d S q σ
  exact (lintegral_bandSpectralFactorialIntensity_eq_affineSchurRegression h hkm hW hk g hg).trans
    (lintegral_affineSchurRegression_eq_haar_of_invariant S q hW (g ∘ Prod.snd)
      (hg.comp measurable_snd) (fun _ _ _ _ _ ↦ rfl))

end NHBandPoisson
