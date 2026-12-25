module

public import NHBandPoisson.RevisedRingCube
public import NHBandPoisson.RevisedRingRelative
public import NHBandPoisson.OriginDensityProfile
public import NHBandPoisson.GammaMarkedRegression

/-! Pass the cube-exit integral through the pinned-line change of
variables, at an arbitrary fixed spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {m k W : ℕ} (i : Site W (k+1)) (z : ℂ)

def fiberDensity (y : PinnedFreeCoordinates i) :=
  ∫⁻ b, ringLineFiberIntegrand i z (y,b) ∂rowsLaw W (k+1)

def fiberStep (y : PinnedFreeCoordinates i) :=
  pinnedIncrementEquiv k (logMassProfile (ringFiberVector i y))

theorem measurable_fiberStep : Measurable (fiberStep i) :=
  (pinnedIncrementEquiv k).continuous.measurable.comp
    (measurable_logMassProfile.comp (measurable_ringFiberVector i))

theorem fiberDensity_eq (hW : 0<W) (hk : 4≤k+1) (y : PinnedFreeCoordinates i)
    (hy : y ∈ pinnedFreeDomain i) :
    let v := ringFiberVector i y
    fiberDensity i z y =
      ((W*(k+1):ℕ):ℝ≥0∞)⁻¹ * (rowActionDensity v (z • v) * expectedInvariantJacobian z v) := by
  intro v
  let x := (pinnedSpectralCoordinate i).symm (z,y)
  have hx : x ∈ pinnedDomain i := by
    change ∀ j,pinnedVector i x j≠0
    rw [pinnedVector_symm_spectral_eq_ringFiberVector]
    exact hy
  have h := lintegral_ringLineFiber_rows hW (by omega : 3≤k+1) i z y hy
  dsimp only at h
  have hpin : x i = z := pinnedSpectralCoordinate_symm_pin i z y
  rw [expectedPinnedSquaredJacobian_eq_invariant i hx,hpin,pinnedSpectralCoordinate_symm_pin,
    pinnedVector_symm_spectral_eq_ringFiberVector] at h
  exact h

theorem fiber_moment (m k : ℕ) (hk : 4≤k+1)
    {F : RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F) :
    let j : Site (m+2) (k+1) := (0,0)
    (∫⁻ y in pinnedFreeDomain j, fiberDensity j z y * F (fiberStep j y)) =
      ((((m+2)*(k+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth (m+1) k*profileSpectralWeight m k z)*
        ∫⁻ y, ringProfileWeight m k z y*F y ∂pinnedIncrementMeasure k := by
  intro j
  let e := pinnedIncrementEquiv k
  let H (y : RingIncrements (k+1)) := ringProfileWeight m k z y*F y
  have hH : Measurable H := (measurable_ringProfileWeight m k z).mul hF
  have hF' : Measurable (fun y : Fin k → ℝ ↦ F (e y)) := hF.comp e.continuous.measurable
  have hp := lintegral_ringKacRice_profile (m+1) k (by omega) z hF'
  have hm : Measurable (fun p ↦ ringLineFiberIntegrand j z p * F (e (logMassProfile (ringFiberVector j p.1)))) :=
    (measurable_ringLineFiberIntegrand j z).mul
    ((hF.comp (measurable_fiberStep j)).comp measurable_fst)
  dsimp only at hp
  rw [ringFiberMeasure,lintegral_prod _ hm.aemeasurable] at hp
  have hpro : (∫⁻ y in pinnedFreeDomain j, fiberDensity j z y * F (fiberStep j y)) =
      ((((m+2)*(k+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth (m+1) k)*
        ∫⁻ u, logProfileWeight m k (z,u)*F (e u) := by
    refine Eq.trans ?_ hp
    apply lintegral_congr
    intro y
    exact (lintegral_mul_const _ ((measurable_ringLineFiberIntegrand j z).comp
      (measurable_const.prodMk measurable_id))).symm
  rw [hpro]
  have h (y : Fin k → ℝ) : logProfileWeight m k (z,y)*F (e y)=profileSpectralWeight m k z*H (e y) := by
    rw [logProfileWeight_eq_ringProfileWeight,mul_assoc]
  simp_rw [h]
  change _*(∫⁻ y : Fin k → ℝ, profileSpectralWeight m k z*(H ∘ e) y)=_
  rw [lintegral_const_mul _ (hH.comp e.continuous.measurable),← mul_assoc,lintegral_pinnedIncrementMeasure hH]
  rfl

def exitWeight (k : ℕ) (η : ℝ) :=
  (incrementCube (k+1) η)ᶜ.indicator (fun y ↦ ENNReal.ofReal (Real.exp ‖y.val‖))

theorem measurable_exitWeight (η : ℝ) : Measurable (exitWeight k η) :=
  (ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp).indicator
    (measurableSet_incrementCube _ _).compl

theorem fiber_exit (hk : 4≤k+1) {T : ℝ} (he : CubeExit (m+2) k z T m) :
    let j : Site (m+2) (k+1) := (0,0)
    (∫⁻ y in pinnedFreeDomain j, fiberDensity j z y * exitWeight k (T*columnEta (m+2)) (fiberStep j y)) ≤
      ENNReal.ofReal (8*Real.exp 1*((m+2:ℕ):ℝ)⁻¹^5)*finiteRingDensity (m+2) (k+1) z := by
  intro j
  have hd : finiteRingDensity (m+2) (k+1) z = ∫⁻ y in pinnedFreeDomain j, fiberDensity j z y := by
    rw [← ringKacRiceDensity_eq_finiteRingDensity (by omega) hk j]
    change (∫⁻ p, ringLineFiberIntegrand j z p ∂ringFiberMeasure j) = _
    rw [ringFiberMeasure,lintegral_prod _ (measurable_ringLineFiberIntegrand j z).aemeasurable]
    rfl
  have hone := fiber_moment z m k hk (measurable_const (a := (1:ℝ≥0∞)))
  dsimp only at hone
  simp only [mul_one] at hone
  rw [fiber_moment z m k hk (measurable_exitWeight _),hd,hone,mul_left_comm
    (ENNReal.ofReal (8*Real.exp 1*((m+2:ℕ):ℝ)⁻¹^5))]
  apply mul_le_mul' le_rfl
  unfold exitWeight
  simp_rw [← Set.indicator_mul_right]
  rw [lintegral_indicator (measurableSet_incrementCube _ _).compl]
  simp_rw [mul_comm (ringProfileWeight m k z _) (ENNReal.ofReal _)]
  exact he

theorem normalized_increment (y : PinnedFreeCoordinates i) (b : Fin (k+1)) :
    Real.log (normalizedMass (ringFiberVector i y) (b+1)) -
      Real.log (normalizedMass (ringFiberVector i y) b) = (fiberStep i y).val b := by
  have h (x : Fin k → ℝ) (c : Fin (k+1)) :
      Real.log (pinnedProfileMass x c) = pinnedRealProfile x c := by
    refine Fin.cases ?_ (fun a ↦ ?_) c <;> simp [pinnedProfileMass]
  rw [normalizedMass,h,h,fiberStep,pinnedIncrementEquiv_val,logMassIncrements,finRotate_apply]

end NHBandPoisson.RevisedRing
