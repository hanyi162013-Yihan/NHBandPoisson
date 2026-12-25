module

public import NHBandPoisson.GinibreCayleyVandermonde
public import NHBandPoisson.GinibreRankOneUnitaryCircle

/-! The one-dimensional Cayley weight pushes to circle Haar measure.
This identifies the reference measure for the eigenangle change of variables. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace NHBandPoisson

local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary (Fin 1)
local notation "V" => (Fin 1 × Fin 1 → ℝ)

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
local instance : Unique (Fin 1 × Fin 1) :=
  ⟨⟨(0,0)⟩,fun _ ↦ Subsingleton.elim _ _⟩

def ginibreScalarCayleyWeight (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1+x^2)⁻¹)

theorem measurable_ginibreScalarCayleyWeight : Measurable ginibreScalarCayleyWeight := by
  unfold ginibreScalarCayleyWeight
  fun_prop

def ginibreScalarCayleyMeasure : Measure ℝ := volume.withDensity ginibreScalarCayleyWeight

def ginibreScalarCayleyCoordinates (x : ℝ) : V := fun _ ↦ x

private theorem measurePreserving_ginibreScalarCayleyCoordinates :
    MeasurePreserving ginibreScalarCayleyCoordinates volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 × Fin 1 ↦ ℝ)).symm
    (MeasurableEquiv.piUnique _)

private theorem ginibreScalarCayleyCoordinates_matrix (x : ℝ) :
    ginibreHermitianCoordinateMap 1 (ginibreScalarCayleyCoordinates x) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (x:ℂ)) := by
  ext i j
  have h : i=j := Subsingleton.elim _ _
  subst j
  rw [ginibreHermitianCoordinateMap_apply,ginibreHermitianRealCoordinates,
    hermitianMatrixOfCoordinates_diag,Matrix.diagonal_apply_eq]
  rfl

private theorem ginibreScalarCayleyCoordinates_density (x : ℝ) :
    ginibreCayleyCoordinateDensity (ginibreScalarCayleyCoordinates x) =
      ginibreScalarCayleyWeight x := by
  unfold ginibreCayleyCoordinateDensity ginibreCayleyDensity ginibreScalarCayleyWeight
  rw [ginibreScalarCayleyCoordinates_matrix,Matrix.det_fin_one,ginibreCayleyDenominator,
    Matrix.sub_apply,Matrix.one_apply_eq,Matrix.smul_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
  norm_num only [Nat.mul_one]
  rw [ginibreScalarCayley_norm_denominator_sq]

theorem map_ginibreScalarCayleyMeasure_coordinates :
    ginibreScalarCayleyMeasure.map ginibreScalarCayleyCoordinates =
      ginibreCayleyCoordinateMeasure 1 := by
  let H := ginibreScalarCayleyCoordinates
  have h := measurePreserving_ginibreScalarCayleyCoordinates
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  unfold ginibreScalarCayleyMeasure ginibreCayleyCoordinateMeasure
  rw [lintegral_map hf h.measurable,lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ)
    (g := fun x ↦ f (H x)) measurable_ginibreScalarCayleyWeight (hf.comp h.measurable),
    lintegral_withDensity_eq_lintegral_mul _ measurable_ginibreCayleyCoordinateDensity hf]
  rw [← h.lintegral_comp (measurable_ginibreCayleyCoordinateDensity.mul hf)]
  simp only [H,Pi.mul_apply,ginibreScalarCayleyCoordinates_density]

def ginibreScalarCayleyAngle (x : ℝ) : A :=
  ginibreRankOneUnitaryAngle.symm (ginibreCayleyCoordinateUnitary (ginibreScalarCayleyCoordinates x))

theorem measurable_ginibreScalarCayleyAngle : Measurable ginibreScalarCayleyAngle :=
  ginibreRankOneUnitaryAngle.symm.continuous.measurable.comp
    (measurable_ginibreCayleyCoordinateUnitary.comp
      measurePreserving_ginibreScalarCayleyCoordinates.measurable)

theorem toCircle_ginibreScalarCayleyAngle (x : ℝ) :
    (AddCircle.toCircle (ginibreScalarCayleyAngle x):ℂ) = ginibreScalarCayley x := by
  let v := ginibreCayleyCoordinateUnitary (ginibreScalarCayleyCoordinates x)
  have h := congrArg ginibreRankOneUnitaryCircle (ginibreRankOneUnitaryAngle.apply_symm_apply v)
  have hZ : AddCircle.toCircle (ginibreScalarCayleyAngle x) = ginibreRankOneUnitaryCircle v := by
    change ginibreRankOneUnitaryCircle (ginibreRankOneUnitaryAngle (ginibreScalarCayleyAngle x))=_ at h
    have hA (a : A) : ginibreRankOneUnitaryAngle a =
        ginibreRankOneUnitaryCircle.symm (AddCircle.toCircle a) := by
      unfold ginibreRankOneUnitaryAngle
      rw [Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply]
      rfl
    rwa [hA,MulEquiv.apply_symm_apply] at h
  rw [hZ]
  change v.val 0 0=_
  have hv : v.val = Matrix.diagonal (fun _ : Fin 1 ↦ ginibreScalarCayley x) := by
    unfold v ginibreCayleyCoordinateUnitary
    have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ (x:ℂ))).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr
      (fun _ ↦ by change star (x:ℂ)=(x:ℂ); simp)
    have h := ginibreScalarCayleyCoordinates_matrix x
    exact (congrArg (fun H : Matrix (Fin 1) (Fin 1) ℂ ↦
      ginibreCayleyNumerator H*(ginibreCayleyDenominator H)⁻¹) h).trans
      (ginibreCayley_diagonal_val (fun _ : Fin 1 ↦ x) hD)
  rw [hv,Matrix.diagonal_apply_eq]

theorem map_ginibreScalarCayleyMeasure_angle :
    ginibreScalarCayleyMeasure.map ginibreScalarCayleyAngle =
      ginibreCayleyUnitaryMeasure 1 univ • (AddCircle.haarAddCircle : Measure A) := by
  let e := ginibreRankOneUnitaryAngle.toMeasurableEquiv
  have h := (measurePreserving_ginibreRankOneUnitaryAngle.symm e).map_eq
  change ginibreScalarCayleyMeasure.map (ginibreRankOneUnitaryAngle.symm ∘
    ginibreCayleyCoordinateUnitary ∘ ginibreScalarCayleyCoordinates) = _
  rw [← Measure.map_map ginibreRankOneUnitaryAngle.symm.continuous.measurable
      (measurable_ginibreCayleyCoordinateUnitary.comp
        measurePreserving_ginibreScalarCayleyCoordinates.measurable),
    ← Measure.map_map measurable_ginibreCayleyCoordinateUnitary
      measurePreserving_ginibreScalarCayleyCoordinates.measurable,
    map_ginibreScalarCayleyMeasure_coordinates]
  change (ginibreCayleyUnitaryMeasure 1).map ginibreRankOneUnitaryAngle.symm = _
  conv_lhs => rw [ginibreCayleyUnitaryMeasure_eq_haar]
  rw [Measure.map_smul _ ginibreRankOneUnitaryAngle.symm.continuous.measurable.aemeasurable,
    show (complexUnitaryHaar (Fin 1)).map ginibreRankOneUnitaryAngle.symm =
    (AddCircle.haarAddCircle : Measure A) from h]

end NHBandPoisson
