module

public import NHBandPoisson.SchurFlagFrameBaseJacobian
public import NHBandPoisson.SchurFlagPivotTransport
public import NHBandPoisson.SchurFlagRecenterFrame

/-! The full Jacobian of the Gaussian columns in affine flag coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m
local notation "V" => Matrix R (Fin k) ℂ

def schurFlagGaussianFrame (x : E) : V :=
  schurFlagLocalFrame x * schurFlagUpperDirection k m x

def schurFlagFrameDirections (k m : ℕ) : SchurFlagChartCoordinates k m →ₗ[ℂ]
    Matrix (Fin k ⊕ Fin m) (Fin k) ℂ where
  toFun u := Matrix.fromRows (schurFlagLowerDirection k m u) (schurFlagComplementDirection k m u)
  map_add' _ _ := by ext (i | i) j <;> simp
  map_smul' _ _ := by ext (i | i) j <;> simp

theorem schurFlagLocalFrame_eq_const_add (u : E) :
    schurFlagLocalFrame u = Matrix.fromRows 1 0 + schurFlagFrameDirections k m u := by
  ext (i | i) j
  · rfl
  · change schurFlagComplementDirection k m u i j = 0 + schurFlagComplementDirection k m u i j
    rw [zero_add]

private theorem schurFlagFrameDirections_recenter (x u : E) :
    schurFlagChangeFrame x * schurFlagFrameDirections k m (schurFlagRecenter x u) =
      schurFlagFrameDirections k m u := by
  have hx := schurFlagChangeFrame_mul_localFrame_recenter x u
  have h0 := schurFlagChangeFrame_mul_localFrame_recenter x (0 : E)
  simp only [map_zero,add_zero] at h0
  rw [schurFlagLocalFrame_eq_const_add (schurFlagRecenter x u),Matrix.mul_add,
    schurFlagLocalFrame_eq_const_add (x+u),map_add,← add_assoc] at hx
  rw [schurFlagLocalFrame_eq_const_add (0 : E),map_zero,add_zero,
    schurFlagLocalFrame_eq_const_add x] at h0
  rw [h0] at hx
  exact add_left_cancel hx

def schurFlagFrameDerivative (x : E) : E →ₗ[ℂ] V :=
  (mulRightLinearMap R ℂ (schurFlagUpperDirection k m x)).comp (schurFlagFrameDirections k m) +
    (mulLeftLinearMap (Fin k) ℂ (schurFlagLocalFrame x)).comp (schurFlagUpperDirection k m)

theorem hasStrictFDerivAt_schurFlagGaussianFrame (x : E) :
    HasStrictFDerivAt schurFlagGaussianFrame (schurFlagFrameDerivative x).toContinuousLinearMap x := by
  let P := (schurFlagFrameDirections k m).toContinuousLinearMap
  let T := (schurFlagUpperDirection k m).toContinuousLinearMap
  let B := (mulLinearMap (l := R) (m := Fin k) (n := Fin k) (A := ℂ) ℂ).toContinuousBilinearMap
  have hp : HasStrictFDerivAt schurFlagLocalFrame P x := by
    have hFun : schurFlagLocalFrame = fun u : E ↦ Matrix.fromRows 1 0 + P u :=
      funext schurFlagLocalFrame_eq_const_add
    rw [hFun]
    exact (P.hasStrictFDerivAt (x := x)).const_add (Matrix.fromRows 1 0)
  have ht : HasStrictFDerivAt (schurFlagUpperDirection k m) T x := T.hasStrictFDerivAt
  have hh := B.hasStrictFDerivAt_of_bilinear hp ht
  refine hh.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  change schurFlagLocalFrame x * schurFlagUpperDirection k m u +
      schurFlagFrameDirections k m u * schurFlagUpperDirection k m x =
      schurFlagFrameDirections k m u * schurFlagUpperDirection k m x +
        schurFlagLocalFrame x * schurFlagUpperDirection k m u
  exact add_comm _ _

def schurFlagFrameLeftCoordinates (L : Matrix R R ℂ) : E →ₗ[ℂ] E :=
  let C := schurFlagChartReadout k m
  C.toLinearMap ∘ₗ mulLeftLinearMap (Fin k) ℂ L ∘ₗ C.symm.toLinearMap

theorem det_schurFlagFrameLeftCoordinates (L : Matrix R R ℂ) :
    LinearMap.det (schurFlagFrameLeftCoordinates L) = L.det ^ k := by
  rw [schurFlagFrameLeftCoordinates,LinearMap.det_conj,det_schurFlagResidualLeftMul]

theorem schurFlagFrameDerivative_coordinates (x : E) :
    (schurFlagChartReadout k m).toLinearMap.comp (schurFlagFrameDerivative x) =
      (schurFlagFrameLeftCoordinates (schurFlagChangeFrame x)).comp
        ((schurFlagFrameAssemblyDerivative (schurFlagUpperDirection k m x)).comp
          (schurFlagRecenter x)) := by
  apply LinearMap.ext
  intro u
  let C := schurFlagChartReadout k m
  let B := schurFlagLowerDirection k m
  let Y := schurFlagComplementDirection k m
  let T := schurFlagUpperDirection k m
  let w := schurFlagRecenter x u
  let F := schurFlagChangeFrame x
  change C (schurFlagFrameDirections k m u * T x + schurFlagLocalFrame x * T u) =
    C (F * C.symm (schurFlagFrameAssemblyDerivative (T x) w))
  rw [schurFlagFrameAssemblyDerivative_apply,← schurFlagChartReadout_fromRows,C.symm_apply_apply]
  have hU : T w = T u :=
    schurFlagRecenterAction_upper _ _ (schurFlagLocalTop_inv_transpose_upper x) u
  have hV : F * Matrix.fromRows 1 (0 : Matrix (Fin m) (Fin k) ℂ) = schurFlagLocalFrame x := by
    dsimp only [F]
    rw [schurFlagChangeFrame,Matrix.fromBlocks_mul_fromRows]
    simp [schurFlagLocalFrame,schurFlagLocalTop]
  have hR : Matrix.fromRows (B w * T x + T w) (Y w * T x) =
      schurFlagFrameDirections k m w * T x +
        Matrix.fromRows 1 (0 : Matrix (Fin m) (Fin k) ℂ) * T w := by
    change _ = Matrix.fromRows (B w) (Y w) * T x + Matrix.fromRows 1 0 * T w
    simp only [Matrix.fromRows_mul,Matrix.one_mul,Matrix.zero_mul]
    ext (i | i) j <;> simp
  rw [hR,Matrix.mul_add,← Matrix.mul_assoc F,← Matrix.mul_assoc F,
    schurFlagFrameDirections_recenter x u,hV,hU]

theorem det_schurFlagGaussianFrame_coordinates (x : E) :
    LinearMap.det ((schurFlagChartReadout k m).toLinearMap.comp (schurFlagFrameDerivative x)) =
      (∏ p : FlagLowerEntry k, schurFlagUpperDirection k m x p.1 p.1) *
        ∏ j : Fin k, (schurFlagUpperDirection k m x j j)^m := by
  rw [schurFlagFrameDerivative_coordinates,LinearMap.det_comp,LinearMap.det_comp,
    det_schurFlagFrameLeftCoordinates,det_schurFlagChangeFrame,one_pow,one_mul,
    det_schurFlagRecenter,mul_one,det_schurFlagFrameAssemblyDerivative]
  exact schurFlagUpperDirection_isUpperTriangular x

theorem abs_det_fderiv_schurFlagGaussianFrame_coordinates (x : E) :
    |(fderiv ℝ (fun z : E ↦ schurFlagChartReadout k m (schurFlagGaussianFrame z)) x).det| =
      (∏ p : FlagLowerEntry k, ‖schurFlagUpperDirection k m x p.1 p.1‖ ^ 2) *
        ∏ j : Fin k, ‖schurFlagUpperDirection k m x j j‖ ^ (2*m) := by
  let L := (schurFlagChartReadout k m).toLinearMap.comp (schurFlagFrameDerivative x)
  have h := ((schurFlagChartReadout k m).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp x
    (hasStrictFDerivAt_schurFlagGaussianFrame x).hasFDerivAt).restrictScalars ℝ
  have hDeriv : HasFDerivAt
      (fun z : E ↦ schurFlagChartReadout k m (schurFlagGaussianFrame z))
      (L.toContinuousLinearMap.restrictScalars ℝ) x := h
  rw [hDeriv.fderiv]
  change |LinearMap.det (L.restrictScalars ℝ)| = _
  rw [LinearMap.det_restrictScalars,show L = _ from rfl,det_schurFlagGaussianFrame_coordinates,
    Algebra.norm_complex_eq]
  change |Complex.normSq
    ((∏ p : FlagLowerEntry k, schurFlagUpperDirection k m x p.1 p.1) *
      ∏ j : Fin k, (schurFlagUpperDirection k m x j j)^m)| = _
  rw [abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,
    norm_mul,mul_pow,norm_prod,norm_prod,Finset.prod_pow,Finset.prod_pow]
  congr 1
  rw [← Finset.prod_pow,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [norm_pow,← pow_mul,Nat.mul_comm m 2]

end NHBandPoisson
