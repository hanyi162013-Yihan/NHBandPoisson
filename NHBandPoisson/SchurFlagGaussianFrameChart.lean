module

public import NHBandPoisson.SchurFlagFrameJacobian
public import NHBandPoisson.SchurFlagChartCompleteness
public import NHBandPoisson.RegularFiberArea

/-! Global change of variables for Gaussian columns with invertible leading minors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m
local notation "V" => Matrix R (Fin k) ℂ

def schurFlagGaussianFrameDomain (k m : ℕ) : Set (SchurFlagChartCoordinates k m) :=
  {x | (schurFlagUpperDirection k m x).det ≠ 0}

def schurFlagGaussianFrameRange (k m : ℕ) : Set (Matrix (Fin k ⊕ Fin m) (Fin k) ℂ) :=
  {M | ∀ j : Fin k, (flagLeadingMinor M j).det ≠ 0}

theorem measurableSet_schurFlagGaussianFrameDomain :
    MeasurableSet (schurFlagGaussianFrameDomain k m) :=
  (measurableSet_eq_fun
    ((schurFlagUpperDirection k m).toContinuousLinearMap.continuous.matrix_det.measurable)
    measurable_const).compl

theorem measurableSet_schurFlagGaussianFrameRange :
    MeasurableSet (schurFlagGaussianFrameRange k m) := by
  rw [show schurFlagGaussianFrameRange k m = ⋂ j : Fin k, {M : V | (flagLeadingMinor M j).det ≠ 0}
    by ext M; simp [schurFlagGaussianFrameRange]]
  refine MeasurableSet.iInter (fun j ↦ (measurableSet_eq_fun ?_ measurable_const).compl)
  exact ((continuous_id.matrix_submatrix (Sum.inl ∘ flagPrefixIndex j) (flagPrefixIndex j)).matrix_det.measurable)

theorem schurFlagGaussianFrame_mapsTo :
    MapsTo schurFlagGaussianFrame (schurFlagGaussianFrameDomain k m) (schurFlagGaussianFrameRange k m) := by
  intro x hx j
  let T := schurFlagUpperDirection k m x
  let P := T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)
  have hT : T.IsUpperTriangular := schurFlagUpperDirection_isUpperTriangular x
  have hP : P.IsUpperTriangular := by
    intro a b h
    exact hT (show flagPrefixIndex j b < flagPrefixIndex j a from h)
  have hDet : P.det ≠ 0 :=
    hP.det_ne_zero_iff.mpr (fun a ↦ hT.det_ne_zero_iff.mp hx (flagPrefixIndex j a))
  change (flagLeadingMinor (schurFlagLocalFrame x * T) j).det ≠ 0
  rw [flagLeadingMinor_mul _ T hT,Matrix.det_mul,det_flagLeadingMinor_schurFlagLocalFrame,one_mul]
  exact hDet

theorem schurFlagGaussianFrame_surjOn :
    SurjOn schurFlagGaussianFrame (schurFlagGaussianFrameDomain k m) (schurFlagGaussianFrameRange k m) := by
  intro M hM
  let v := flagBasisChartCoordinates M
  let U := flagBasisNormalizer M
  let T := U⁻¹
  let B := schurFlagLowerDirection k m v
  let Y := schurFlagComplementDirection k m v
  have hU : IsUnit U.det := isUnit_iff_ne_zero.mpr (flagBasisNormalizer_det_ne_zero M hM)
  have hT : T.IsUpperTriangular := upperTriangular_nonsing_inv _ (flagBasisNormalizer_isUpperTriangular M)
  let x := schurFlagResidualReadout k m (B+T,Y)
  obtain ⟨hF,hTx⟩ := schurFlagCoordinate_assemble B T Y
    (fun _ _ h ↦ schurFlagLowerDirection_apply_of_le v h) hT
  refine ⟨x,?_ ,?_⟩
  · change (schurFlagUpperDirection k m x).det ≠ 0
    rw [hTx,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (isUnit_iff_ne_zero.mp hU)
  · change schurFlagLocalFrame x * schurFlagUpperDirection k m x = M
    rw [hTx,hF,show Matrix.fromRows (1+B) Y = schurFlagLocalFrame v from rfl,
      schurFlagLocalFrame_flagBasisChartCoordinates M hM,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv U hU,Matrix.mul_one]

theorem schurFlagGaussianFrame_injOn :
    InjOn schurFlagGaussianFrame (schurFlagGaussianFrameDomain k m) := by
  intro x hx y hy hxy
  let T (z : E) := schurFlagUpperDirection k m z
  let M (z : E) := schurFlagGaussianFrame z
  have hN (z : E) (hz : z ∈ schurFlagGaussianFrameDomain k m) :
      M z * flagBasisNormalizer (M z) = schurFlagLocalFrame z := by
    have h := flagBasisNormalizer_mul_eq_of_upperTriangular (schurFlagLocalFrame z)
      (fun j ↦ by rw [det_flagLeadingMinor_schurFlagLocalFrame]; exact one_ne_zero)
      (T z) (schurFlagUpperDirection_isUpperTriangular z) hz
    change M z * flagBasisNormalizer (M z) =
      schurFlagLocalFrame z * flagBasisNormalizer (schurFlagLocalFrame z) at h
    simpa only [flagBasisNormalizer_schurFlagLocalFrame,Matrix.mul_one] using h
  have hEq : M x = M y := hxy
  have hF : schurFlagLocalFrame x = schurFlagLocalFrame y := by
    rw [← hN x hx,← hN y hy,hEq]
  apply schurFlagCoordinate_eq_of_frame_and_upper _ _ hF
  change T x = T y
  have hM : schurFlagLocalFrame x * T x = schurFlagLocalFrame x * T y := by
    change schurFlagLocalFrame x * T x = schurFlagLocalFrame y * T y at hxy
    rwa [← hF] at hxy
  ext i j
  have he : (schurFlagLocalFrame x) *ᵥ (fun r ↦ T x r j) =
      (schurFlagLocalFrame x) *ᵥ (fun r ↦ T y r j) := by
    funext r
    exact congrArg (fun A : V ↦ A r j) hM
  exact congrFun (schurFlagLocalFrame_mulVec_injective x he) i

theorem image_schurFlagGaussianFrame :
    schurFlagGaussianFrame '' schurFlagGaussianFrameDomain k m = schurFlagGaussianFrameRange k m :=
  Subset.antisymm schurFlagGaussianFrame_mapsTo.image_subset schurFlagGaussianFrame_surjOn

theorem setLIntegral_schurFlagGaussianFrameChart
    (g : E → ℝ≥0∞) :
    (∫⁻ z in schurFlagChartReadout k m '' schurFlagGaussianFrameRange k m, g z) =
      ∫⁻ x in schurFlagGaussianFrameDomain k m,
        ENNReal.ofReal ((∏ p : FlagLowerEntry k, ‖schurFlagUpperDirection k m x p.1 p.1‖ ^ 2) *
          ∏ j : Fin k, ‖schurFlagUpperDirection k m x j j‖ ^ (2*m)) *
          g (schurFlagChartReadout k m (schurFlagGaussianFrame x)) := by
  rw [← image_schurFlagGaussianFrame,Set.image_image]
  let f (x : E) := schurFlagChartReadout k m (schurFlagGaussianFrame x)
  have hDeriv (x : E) : HasFDerivAt f (fderiv ℝ f x) x := by
    have h := (((schurFlagChartReadout k m).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp x
      (hasStrictFDerivAt_schurFlagGaussianFrame x).hasFDerivAt).restrictScalars ℝ)
    exact h.fderiv ▸ h
  have hArea := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    measurableSet_schurFlagGaussianFrameDomain (fun x _ ↦ (hDeriv x).hasFDerivWithinAt)
    (show InjOn f (schurFlagGaussianFrameDomain k m) from
      (schurFlagChartReadout k m).injective.comp_injOn schurFlagGaussianFrame_injOn) g
  refine hArea.trans ?_
  apply setLIntegral_congr_fun measurableSet_schurFlagGaussianFrameDomain
  intro x _
  change ENNReal.ofReal |(fderiv ℝ (fun z : E ↦ schurFlagChartReadout k m (schurFlagGaussianFrame z)) x).det| *
    g (f x) = _
  rw [abs_det_fderiv_schurFlagGaussianFrame_coordinates]

end NHBandPoisson
