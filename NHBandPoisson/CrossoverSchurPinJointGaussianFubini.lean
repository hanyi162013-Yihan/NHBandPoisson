module

public import NHBandPoisson.CrossoverSchurPinSampler
public import NHBandPoisson.CrossoverSchurPinFourValues
public import Mathlib.MeasureTheory.Integral.Prod

/-! On bounded nondegenerate families of Schur costs, the pin and
random path integrals commute for observables of exponential growth. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "State" => (C(unitInterval, F → ℝ) × C(unitInterval, F → F → ℂ))
local notation "Path" => C(unitInterval,EuclideanSpace ℂ (F×F))

theorem integral_crossoverSchurPinPath_weighted_eq_sample (z w : ℂ) (x : State)
    (f : ℂ→ℂ) (hf : Measurable f) :
    (∫ u : ℂ,Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x) • f u)=
      crossoverSchurPinPathMass z w x •
        ∫ g,f (crossoverSchurPinSample (crossoverSchurPinPathCoefficients z w x) g) ∂circularGaussian 1 := by
  let E (u : ℂ) := crossoverSourcePositiveContinuumCost !![z,u;0,w] x
  let m := crossoverSchurPinPathMass z w x
  have hm : 0<m := crossoverSchurPinPathMass_pos z w x
  have hSquare : CrossoverSchurPinHasSquare E := crossoverSchurPinHasSquare_continuum z w x
  have hw : Measurable (fun u ↦ Real.exp (-E u)) := (crossoverSchurPinHasSquare.regular hSquare).1
  have hS := integral_crossoverSchurPinLaw_eq_sample E hSquare f hf
  change (∫ u,f u ∂crossoverSchurPinLaw E)=
    ∫ g,f (crossoverSchurPinSample (crossoverSchurPinPathCoefficients z w x) g) ∂circularGaussian 1 at hS
  rw [← hS,crossoverSchurPinLaw]
  change (∫ u,Real.exp (-E u) • f u)=m •
    (∫ u,f u ∂volume.withDensity (fun u ↦ ENNReal.ofReal (Real.exp (-E u)/m)))
  rw [integral_withDensity_eq_integral_toReal_smul (hw.div_const m).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hPoint (u : ℂ) : (ENNReal.ofReal (Real.exp (-E u)/m)).toReal • f u=
      m⁻¹ • (Real.exp (-E u) • f u) := by
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hm.le),smul_smul,div_eq_inv_mul]
  simp_rw [hPoint,integral_smul,smul_smul,mul_inv_cancel₀ hm.ne',one_smul]

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 5600000 in
theorem crossoverSchurPin_joint_gaussian_fubini (P : Measure (State×Path)) [IsFiniteMeasure P]
    (z w : ℂ) (f : ((State × Path) × ℂ) → ℂ) (hf : Measurable f)
    {p C K b : ℝ} (hp : 0<p) (hK : 0≤K)
    (hCoeff : ∀ᵐ x ∂P,(∀ i, |crossoverSchurPinPathCoefficients z w x.1 i| ≤ C) ∧
      p≤crossoverSchurPinPathCoefficients z w x.1 3)
    (hGrowth : ∀ᵐ x ∂P,∀ u,‖f (x,u)‖≤K*Real.exp (b*‖u‖)) :
    let g (q : ((State × Path) × ℂ)) :=
      Real.exp (-crossoverSourcePositiveContinuumCost !![z,q.2;0,w] q.1.1) • f q
    Integrable g (P.prod volume) ∧
      (∫ u : ℂ,∫ x,g (x,u) ∂P)=
        ∫ x,crossoverSchurPinPathMass z w x.1 •
          (∫ v,f (x,crossoverSchurPinSample (crossoverSchurPinPathCoefficients z w x.1) v)
            ∂circularGaussian 1) ∂P := by
  intro g
  let α (x : State×Path) := crossoverSchurPinPathCoefficients z w x.1
  have hForm (x : State×Path) (u : ℂ) :
      crossoverSourcePositiveContinuumCost !![z,u;0,w] x.1=crossoverSchurPinForm (α x) u := by
    obtain ⟨a,ha,c,d,hs⟩ := crossoverSchurPinHasSquare_continuum z w x.1
    exact (crossoverSchurPinForm_of_square _ c a d hs u).1.symm
  have hα (i : Fin 4) : Measurable (fun q : ((State × Path) × ℂ) ↦ α q.1 i) :=
    ((continuous_apply i).comp ((continuous_crossoverSchurPinPathCoefficients z w).comp
      continuous_fst.fst)).measurable
  have hCost : Measurable (fun q : ((State × Path) × ℂ) ↦
      crossoverSourcePositiveContinuumCost !![z,q.2;0,w] q.1.1) := by
    simp only [hForm,crossoverSchurPinForm]
    exact (((hα 0).add ((hα 1).mul (Complex.continuous_re.measurable.comp measurable_snd))).add
      ((hα 2).mul (Complex.continuous_im.measurable.comp measurable_snd))).add
      ((hα 3).mul (Complex.continuous_normSq.measurable.comp measurable_snd))
  have hg : Measurable g := hCost.neg.exp.smul hf
  let A := Real.exp (C+(b+2*C)^2/(2*p))
  let q (u : ℂ) := Real.exp (-(p/2*‖u‖^2))
  have hq : Integrable q := by
    by_contra h
    exact (div_pos Real.pi_pos (half_pos hp)).ne ((integral_undef h).symm.trans
      (integral_complex_exp_neg_mul_norm_sq (half_pos hp)))
  let G (v : ((State × Path) × ℂ)) := (K*A)*q v.2
  have hG : Integrable G (P.prod volume) :=
    (integrable_const (K*A)).mul_prod hq
  have hBound : ∀ᵐ v ∂P.prod volume,‖g v‖≤‖G v‖ := by
    have hM := measurableSet_le hg.norm (by unfold G q; fun_prop : Measurable fun v ↦ ‖G v‖)
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    filter_upwards [hCoeff,hGrowth] with x hx hf
    refine ae_of_all _ fun u ↦ ?_
    change ‖Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x.1) • f (x,u)‖≤_
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,hForm]
    calc
      _ ≤ Real.exp (-crossoverSchurPinForm (α x) u)*(K*Real.exp (b*‖u‖)) :=
        mul_le_mul_of_nonneg_left (hf u) (Real.exp_pos _).le
      _ = K*(Real.exp (b*‖u‖)*Real.exp (-crossoverSchurPinForm (α x) u)) := by ring
      _ ≤ K*(A*q u) := mul_le_mul_of_nonneg_left
        (crossoverSchurPinForm_gaussian_majorant hp b (α x) hx.1 hx.2 u) hK
      _ = _ := by unfold G; rw [Real.norm_of_nonneg (by positivity),mul_assoc]
  have hInt := hG.mono hg.aestronglyMeasurable hBound
  refine ⟨hInt,?_⟩
  rw [← integral_prod_symm g hInt,integral_prod g hInt]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  exact integral_crossoverSchurPinPath_weighted_eq_sample z w x.1 (fun u ↦ f (x,u))
    (hf.comp (measurable_const.prodMk measurable_id))

end NHBandPoisson
