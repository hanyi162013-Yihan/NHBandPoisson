module

public import NHBandPoisson.PoissonDirectionPin

/-! Change the pin column into projective coordinates and integrate out the
other columns by exact pointwise Gaussian regression. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


def directionSlice (M : DirectionArray p) (x : RowOffPin p → ℂ) (Y : DirectionSquare p) :=
  directionPinDensity (-M.col p - (Y+directionMinor M) *ᵥ x) *
    ENNReal.ofReal (‖(Y+directionMinor M).det‖^2)

theorem measurable_directionSlice (M : DirectionArray p) :
    Measurable (fun t : DirectionSquare p × (RowOffPin p → ℂ) ↦ directionSlice M t.2 t.1) := by
  have h : Continuous (fun t : DirectionSquare p × (RowOffPin p → ℂ) ↦ t.1+directionMinor M) :=
    continuous_fst.add continuous_const
  exact (measurable_directionPinDensity.comp
    (continuous_const.sub (h.matrix_mulVec continuous_snd)).measurable).mul
      (h.matrix_det.norm.measurable.pow_const 2).ennreal_ofReal

set_option maxHeartbeats 470000 in
theorem directionOffset_integral (M : DirectionArray p) {f : (RowOffPin p → ℂ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ Z, f (directionOffset (Z+M)) ∂directionArrayLaw p) =
      ∫⁻ x, (∫⁻ Y, directionSlice M x Y ∂directionSquareLaw p) * f x := by
  let G (Z : DirectionArray p) := f (directionOffset (Z+M))
  have hm : Measurable G := hf.comp ((measurable_directionOffset p).comp
    (continuous_id.add continuous_const).measurable)
  let F (Y : DirectionSquare p) (x : RowOffPin p → ℂ) := directionSlice M x Y * f x
  have hF : Measurable (Function.uncurry F) :=
    (measurable_directionSlice M).mul (hf.comp measurable_snd)
  change (∫⁻ Z, G Z ∂directionArrayLaw p) = _
  rw [← (directionJoin_law p).lintegral_comp hm,lintegral_prod
    (fun t ↦ G (directionJoin p t)) (hm.comp (directionJoin_law p).measurable).aemeasurable]
  calc
    _ = ∫⁻ Y, ∫⁻ x, F Y x ∂volume ∂directionSquareLaw p := by
      apply lintegral_congr_ae
      filter_upwards [ae_directionSquare_shift (directionMinor M)] with Y hY
      have he (u : RowOffPin p → ℂ) : G (directionJoin p (Y,u)) =
          f ((Y+directionMinor M)⁻¹ *ᵥ (-(u+M.col p))) := by
        unfold G directionOffset
        rw [directionMinor_add,directionMinor_join,
          show (directionJoin p (Y,u)+M).col p =
            (directionJoin p (Y,u)).col p + M.col p from rfl,directionPin_join]
      simp_rw [he]
      exact directionPin_change _ hY _ hf
    _ = _ := by
      rw [lintegral_lintegral_swap hF.aemeasurable]
      apply lintegral_congr
      intro x
      let S (t : DirectionSquare p × (RowOffPin p → ℂ)) := directionSlice M t.2 t.1
      have hS : Measurable S := measurable_directionSlice M
      have hs : Measurable (directionSlice M x) := by
        change Measurable (S ∘ (fun Y ↦ (Y,x)))
        exact hS.comp (measurable_id.prodMk measurable_const)
      exact lintegral_mul_const (f x) hs

theorem directionSlice_pin (M : DirectionArray p) (x : RowOffPin p → ℂ)
    (Y : DirectionSquare p) (i : RowOffPin p) :
    (-M.col p - (Y+directionMinor M) *ᵥ x) i =
    directionConstraint M x i - gaussianOffPinAction (directionPoint p x) p (Y i) := by
  have hh : gaussianOffPinAction (directionPoint p x) p (Y i) = (Y *ᵥ x) i := by
    simp only [gaussianOffPinAction,directionPoint_free]
    exact dotProduct_comm _ _
  rw [directionConstraint,direction_mul_point,Matrix.add_mulVec,hh]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply]
  ring

theorem directionSlice_regression (M : DirectionArray p) (x : RowOffPin p → ℂ) :
    (∫⁻ Y, directionSlice M x Y ∂directionSquareLaw p) =
      (∏ i, circularGaussianDensity (gaussianRowActionVariance (1/2) (directionPoint p x))
        (directionConstraint M x i)) *
      ∫⁻ Z, ENNReal.ofReal (‖(directionTangent (Z+M) x).det‖^2) ∂directionArrayLaw p := by
  let A := directionPoint p x
  let F (Z : DirectionArray p) := ENNReal.ofReal (‖(directionMinor (Z+M)).det‖^2)
  have hF : Measurable F :=
    ((((continuous_directionMinor p).comp
      (continuous_id.add continuous_const)).matrix_det.norm.measurable).pow_const 2).ennreal_ofReal
  have h := lintegral_pinnedGaussianRows_eq_regression (I:=RowOffPin p) (J:=fun _ ↦ J)
    (σ:=1/2) (by norm_num) (fun _ ↦ A) (fun _ ↦ p) (fun _ ↦ directionPoint_pin _ _)
    (directionConstraint M x) hF
  have h1 (Y : DirectionSquare p) : F (fun i ↦ solvedGaussianRow A p
      (directionConstraint M x i) (Y i)) = ENNReal.ofReal (‖(Y+directionMinor M).det‖^2) := by
    let u (i : RowOffPin p) := directionConstraint M x i - gaussianOffPinAction A p (Y i)
    change ENNReal.ofReal (‖(directionMinor (directionJoin p (Y,u)+M)).det‖^2) = _
    rw [directionMinor_add,directionMinor_join]
  have h2 (Z : DirectionArray p) : F (fun i ↦ gaussianRowAtAction A
      (directionConstraint M x i) (Z i)) = ENNReal.ofReal (‖(directionTangent (Z+M) x).det‖^2) := by
    change ENNReal.ofReal (‖(directionMinor (directionRegress M x Z + M)).det‖^2) = _
    rw [directionMinor_regress]
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro Y
    simp only [directionSlice,directionPinDensity,directionSlice_pin]
    exact congrArg (fun t ↦ (∏ i, circularGaussianDensity (1/2) (directionConstraint M x i -
      gaussianOffPinAction A p (Y i))) * t) (h1 Y).symm
  · apply congrArg (_ * ·)
    exact lintegral_congr h2

end NHBandPoisson

