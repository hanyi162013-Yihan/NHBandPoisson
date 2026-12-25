module

public import NHBandPoisson.CrossoverSchurPinJointLaw
public import NHBandPoisson.RingVarianceProfile

/-! A single standard complex Gaussian realizes every nondegenerate upper
Schur pin. The conditional mean and standard deviation are continuous
functions of the four positive-frame observations. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "V" => Fin 4 → ℝ
local notation "X" => C(unitInterval, Fin 2 → ℝ) × C(unitInterval, Fin 2 → Fin 2 → ℂ)

def crossoverSchurPinSample (a : V) (g : ℂ) : ℂ :=
  (Real.sqrt ((2*a 3)⁻¹):ℂ)*g - ⟨a 1/(2*a 3), a 2/(2*a 3)⟩

/-- A normalized pin test can be sampled by a deterministic affine
transformation of a Gaussian of fixed coordinate variance one. -/
theorem integral_crossoverSchurPinLaw_eq_sample (E : ℂ → ℝ) (hE : CrossoverSchurPinHasSquare E)
    (f : ℂ → ℂ) (hf : Measurable f) :
    (∫ u, f u ∂crossoverSchurPinLaw E) =
      ∫ g, f (crossoverSchurPinSample (crossoverSchurPinCoefficients (E ∘ crossoverSchurPinProbe)) g)
        ∂circularGaussian 1 := by
  obtain ⟨p,hp,c,d,h⟩ := hE
  let a := crossoverSchurPinCoefficients (E ∘ crossoverSchurPinProbe)
  let t := Real.sqrt ((2*p)⁻¹)
  let σ : ℝ≥0 := ⟨(2*p)⁻¹,by positivity⟩
  have h3 : a 3=p := (crossoverSchurPinForm_of_square E c p d h 0).2
  have h12 : a 1 = 2*p*d.re ∧ a 2 = 2*p*d.im := by
    simp [a,crossoverSchurPinCoefficients,crossoverSchurPinProbe,h,Complex.normSq_apply]
    constructor <;> ring
  have hSample (g : ℂ) : crossoverSchurPinSample a g = (t:ℂ)*g-d := by
    unfold crossoverSchurPinSample
    rw [h3,h12.1,h12.2]
    congr 1
    apply Complex.ext <;> dsimp <;> field_simp
  have hMap : (circularGaussian 1).map (fun g : ℂ ↦ (t:ℂ)*g) = circularGaussian σ := by
    rw [circularGaussian_map_real_mul]
    congr 1
    apply NNReal.eq
    change t^2*1 = (2*p)⁻¹
    rw [mul_one,Real.sq_sqrt (by positivity)]
  have hσ : Measurable (fun g : ℂ ↦ (t:ℂ)*g) := by fun_prop
  have hTest : Measurable (fun u : ℂ ↦ f (u-d)) := hf.comp (measurable_id.sub measurable_const)
  have hm := (crossoverSchurPinHasSquare.regular ⟨p,hp,c,d,h⟩).1
  let Z := ∫ u, Real.exp (-E u)
  have hZ : Z = (Real.pi/p)*Real.exp (-c) := by
    rw [show Z = _ from integral_exp_neg_schurPin_of_square hp c d E h,mul_comm]
  have hpos : 0 < Z := hZ ▸ mul_pos (div_pos Real.pi_pos hp) (Real.exp_pos _)
  have hD (u : ℂ) : (Real.exp (-E u)/Z) • f u = Z⁻¹ • (Real.exp (-E u) • f u) := by
    rw [smul_smul,div_eq_inv_mul]
  rw [crossoverSchurPinLaw,integral_withDensity_eq_integral_toReal_smul (hm.div_const Z).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  change (∫ u, (ENNReal.ofReal (Real.exp (-E u)/Z)).toReal • f u) =
    ∫ g, f (crossoverSchurPinSample a g) ∂circularGaussian 1
  simp_rw [fun u ↦ ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg (-E u)) hpos.le),
    hD,integral_smul,integral_schurPin_gaussian_of_square hp c d E h f,← hZ,smul_smul,
    inv_mul_cancel₀ hpos.ne',one_smul,hSample]
  change (∫ v, f (v-d) ∂circularGaussian σ) = _
  rw [← hMap,integral_map hσ.aemeasurable hTest.aestronglyMeasurable]

def crossoverSchurPinPathCoefficients (z w : ℂ) (x : X) : V :=
  crossoverSchurPinCoefficients (fun i ↦ crossoverSourcePositiveContinuumCost !![z,crossoverSchurPinProbe i;0,w] x)

theorem continuous_crossoverSchurPinPathCoefficients (z w : ℂ) : Continuous (crossoverSchurPinPathCoefficients z w) :=
  continuous_crossoverSchurPinCoefficients.comp (continuous_pi fun i ↦
    continuous_crossoverSourcePositiveContinuumCost !![z,crossoverSchurPinProbe i;0,w])

theorem crossoverSchurPinPathCoefficients_precision_pos (z w : ℂ) (x : X) :
    0 < crossoverSchurPinPathCoefficients z w x 3 := by
  obtain ⟨p,hp,c,d,h⟩ := crossoverSchurPinHasSquare_continuum z w x
  exact hp.trans_eq (crossoverSchurPinForm_of_square _ c p d h 0).2.symm

theorem continuous_crossoverSchurPinPathSample (z w : ℂ) :
    Continuous (fun p : X × ℂ ↦ crossoverSchurPinSample (crossoverSchurPinPathCoefficients z w p.1) p.2) := by
  let a := crossoverSchurPinPathCoefficients z w
  have ha (i : Fin 4) : Continuous (fun p : X × ℂ ↦ a p.1 i) :=
    ((continuous_apply i).comp (continuous_crossoverSchurPinPathCoefficients z w)).comp continuous_fst
  have hden (p : X × ℂ) : 2*a p.1 3 ≠ 0 := mul_ne_zero (by norm_num)
    (crossoverSchurPinPathCoefficients_precision_pos z w p.1).ne'
  have hi := ((ha 3).const_mul 2).inv₀ hden
  have hshift := Complex.equivRealProdCLM.symm.continuous.comp (((ha 1).div ((ha 3).const_mul 2) hden).prodMk
    ((ha 2).div ((ha 3).const_mul 2) hden))
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hi)).mul continuous_snd).sub hshift

/-- Averaging any bounded continuous joint observable against the
continuum conditional Gaussian gives a bounded continuous path observable. -/
def crossoverSchurPinFellerTest (z w : ℂ) (f : BoundedContinuousFunction (X × ℂ) ℂ) :
    BoundedContinuousFunction X ℂ := by
  let F (p : X × ℂ) := f (p.1,crossoverSchurPinSample (crossoverSchurPinPathCoefficients z w p.1) p.2)
  have hF : Continuous F := f.continuous.comp (continuous_fst.prodMk (continuous_crossoverSchurPinPathSample z w))
  have hbound (p : X × ℂ) : ‖F p‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  let g (x : X) := ∫ u, F (x,u) ∂circularGaussian 1
  have hg : Continuous g := continuous_of_dominated (bound := fun _ ↦ ‖f‖)
    (fun x ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun u ↦ hbound (x,u)) (integrable_const _) (ae_of_all _ fun u ↦
      hF.comp (continuous_id.prodMk continuous_const))
  refine BoundedContinuousFunction.ofNormedAddCommGroup g hg ‖f‖ (fun x ↦ ?_)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := circularGaussian 1) (ae_of_all _ fun u ↦ hbound (x,u))

theorem crossoverSchurPinFellerTest_apply (z w : ℂ) (f : BoundedContinuousFunction (X × ℂ) ℂ) (x : X) :
    crossoverSchurPinFellerTest z w f x =
      ∫ u, f (x,u) ∂crossoverSchurPinLaw (fun u ↦ crossoverSourcePositiveContinuumCost !![z,u;0,w] x) := by
  exact (integral_crossoverSchurPinLaw_eq_sample _ (crossoverSchurPinHasSquare_continuum z w x)
    _ (f.continuous.measurable.comp (measurable_const.prodMk measurable_id))).symm

end NHBandPoisson
