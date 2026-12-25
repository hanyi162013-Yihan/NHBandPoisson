module

public import NHBandPoisson.CrossoverCompactBridgeLogLikelihoodLimit
public import NHBandPoisson.CrossoverCompactFreeHeatCubicLimit
public import NHBandPoisson.CrossoverCompactHeatChartConvergence
public import NHBandPoisson.GinibreAngularActionMeasurable
public import NHBandPoisson.GinibreAngularHeatRatioMeasurable

/-! The compact log-amplitude is the logarithmic heat ratio with the
exact cyclic Haar Jacobian. The chart readouts are measurable on the
compact increment space. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

def crossoverCompactCyclicLinearJacobian (k l : ℕ) (q : ℝ) : ℝ :=
  let a := ginibreAngularIncrementWeight q
  ((1-a)^(l+1)-(-a)^(l+1))^(k*k)

def crossoverCompactCyclicHaarJacobian (q : ℝ) (X : V) : ℝ :=
  let p := (finRotate (l+1)).symm
  let a := ginibreAngularIncrementWeight q
  |(ginibreCyclicCoordinateJacobianMatrix p a (1-a) X).det| *
    (ginibreAngularProductChartDensity (ginibreCyclicCoordinateTransfer p a (1-a) X)/
      ginibreAngularProductChartDensity X)

theorem crossoverCompactCyclicLinearJacobian_pos {q : ℝ} (hq : 0≤q) (hq₁ : q<1) :
    0<crossoverCompactCyclicLinearJacobian k l q := by
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  obtain ⟨hb,ha⟩ := ginibreAngularIncrementWeight_contracts q hq hq₁
  have hB : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hA : |-a|<b := by
    rw [abs_div,abs_of_pos hB] at ha
    exact (div_lt_one hB).mp ha
  have hPow : (-a)^(l+1)<b^(l+1) := (le_abs_self _).trans_lt (by
    rw [abs_pow]
    exact pow_lt_pow_left₀ hA (abs_nonneg _) (Nat.succ_ne_zero _))
  exact pow_pos (sub_pos.mpr hPow) _

theorem crossoverCompactChartLogAmplitude_eq_heatRealError (t W q : ℝ)
    (X : V) (z : Fin (l+1)→M) (u : Fin (l+1)→G) :
    crossoverCompactChartLogAmplitude t W q X z u=
      ginibreAngularHeatRealError t (crossoverCompactCyclicLinearJacobian k l q)
        (crossoverCompactCyclicHaarJacobian q X)
        (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W q (ginibreCyclicCoordinateMatrix X)) z u := rfl

theorem measurable_crossoverCompactCyclicHaarJacobian_comp
    {Ω : Type*} [MeasurableSpace Ω] (q : ℝ) (X : Ω→V) (z : Ω→Fin (l+1)→M)
    (hX : Measurable X) (hz : Measurable z)
    (hTr : ∀ x,ginibreCyclicCoordinateTransfer (finRotate (l+1)).symm
      (ginibreAngularIncrementWeight q) (1-ginibreAngularIncrementWeight q) (X x)=ginibreCyclicCoordinateEncode (z x)) :
    Measurable (fun x ↦ crossoverCompactCyclicHaarJacobian q (X x)) := by
  let p := (finRotate (l+1)).symm
  let a := ginibreAngularIncrementWeight q
  let T := ginibreCyclicCoordinateTransfer (k:=k) p a (1-a)
  have hD : Measurable (ginibreCyclicCoordinateJacobianMatrix (k:=k) p a (1-a)) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable (fun y ↦ fderiv ℝ T y (Pi.single j 1) i)
    exact (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ T (Pi.single j 1))
  have hAbs : Measurable (fun x ↦ |(ginibreCyclicCoordinateJacobianMatrix (k:=k) p a (1-a) (X x)).det|) :=
    continuous_abs.measurable.comp (continuous_id.matrix_det.measurable.comp (hD.comp hX))
  have hP : Measurable (ginibreAngularProductChartDensity (k:=k) (J:=Fin (l+1))) := by
    unfold ginibreAngularProductChartDensity
    exact Finset.measurable_prod _ fun i _ ↦ measurable_ginibreExponentialChartDensity.comp
      (ginibreAngularCoordinateSlice k i).continuous.measurable
  let : OpensMeasurableSpace (Fin (l+1)→M) :=
    inferInstanceAs (OpensMeasurableSpace (Fin (l+1)→Fin k→Fin k→ℂ))
  have hEnc : Measurable (ginibreCyclicCoordinateEncode (k:=k) (l:=l)) :=
    (continuous_ginibreCyclicCoordinateEncode k l).measurable
  simp only [crossoverCompactCyclicHaarJacobian,hTr]
  exact hAbs.mul ((hP.comp (hEnc.comp hz)).div (hP.comp hX))

theorem measurable_crossoverCompactChartAction_comp {Ω : Type*} [MeasurableSpace Ω]
    (W q : ℝ) (X : Ω→V) (hX : Measurable X) :
    Measurable (fun x ↦ ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W q
      (ginibreCyclicCoordinateMatrix (X x))) := by
  have h : Measurable (fun x ↦ ginibreCyclicCoordinateMatrix (k:=k) (X x)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    let : BorelSpace M := inferInstanceAs (BorelSpace (Fin k→Fin k→ℂ))
    exact ((ginibreHermitianCoordinateMap k).continuous.measurable.comp
      (ginibreAngularCoordinateSlice k i).continuous.measurable).comp hX
  exact (measurable_ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W q).comp h

theorem measurable_crossoverCompactChartLogAmplitude_comp {Ω : Type*} [MeasurableSpace Ω]
    (t W q : ℝ) (X : Ω→V) (z : Ω→Fin (l+1)→M) (u : Ω→Fin (l+1)→G)
    (hX : Measurable X) (hz : Measurable z) (hu : Measurable u)
    (hTr : ∀ x,ginibreCyclicCoordinateTransfer (finRotate (l+1)).symm
      (ginibreAngularIncrementWeight q) (1-ginibreAngularIncrementWeight q) (X x)=ginibreCyclicCoordinateEncode (z x)) :
    Measurable (fun x ↦ crossoverCompactChartLogAmplitude t W q (X x) (z x) (u x)) := by
  simp only [crossoverCompactChartLogAmplitude_eq_heatRealError]
  exact measurable_ginibreAngularHeatRealError k t (crossoverCompactCyclicLinearJacobian k l q)
    _ _ z u (measurable_crossoverCompactCyclicHaarJacobian_comp q X z hX hz hTr)
    (measurable_crossoverCompactChartAction_comp W q X hX) hz hu

theorem crossoverCompactLinearCubicPhase_eq_actionPhase (q W : ℝ)
    (z : Fin (l+1)→M) :
    crossoverCompactLinearCubicPhase q W z=
      crossoverCompactLinearActionPhase (finRotate (l+1)).symm W
        (ginibreCyclicLinearFilterInverse (finRotate (l+1)).symm (ginibreAngularIncrementWeight q)
          (1-ginibreAngularIncrementWeight q) (l+1) z) := by
  simp only [crossoverCompactLinearCubicPhase,crossoverCompactLinearActionPhase,
    sum_im_ginibreAngularLogCubic_eq_mixed_re]
  ring

end NHBandPoisson
