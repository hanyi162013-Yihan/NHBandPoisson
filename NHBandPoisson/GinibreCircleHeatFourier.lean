module

public import NHBandPoisson.GinibreAlternatingCircleHeat
public import NHBandPoisson.GinibreWeylAlternantNorm
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Fourier modes of the one-angle heat kernel give explicit
eigenfunctions of the alternating heat kernel in every rank. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

local notation "A" => AddCircle (2*Real.pi)
local notation "ν" => (AddCircle.haarAddCircle : Measure A)
local notation "χ" => (@fourier (2*Real.pi))

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def ginibreCircleFourierHeatFactor (t : ℝ≥0) (n : ℤ) : ℂ :=
  Complex.exp (-((t:ℝ):ℂ)*(n:ℂ)^2/2)

theorem integral_ginibreCircleHeatLaw_fourier (t : ℝ≥0) (n : ℤ) :
    (∫ a : A, χ n a ∂ginibreCircleHeatLaw (2*Real.pi) t) =
      ginibreCircleFourierHeatFactor t n := by
  let q : ℝ → A := (↑)
  have hq : Measurable q := AddCircle.measurable_mk'
  have hχ : Continuous (χ n) := (χ n).continuous
  change (∫ a : A, χ n a ∂(gaussianReal 0 t).map q) = _
  rw [integral_map hq.aemeasurable hχ.aestronglyMeasurable]
  have hF (y : ℝ) : χ n (q y) = Complex.exp (((y*(n:ℝ):ℝ):ℂ)*Complex.I) := by
    rw [show q y=(y:A) by rfl,fourier_coe_apply]
    congr 1
    push_cast
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]
  simp_rw [hF]
  have hEq : (∫ y : ℝ, Complex.exp (((y*(n:ℝ):ℝ):ℂ)*Complex.I) ∂gaussianReal 0 t) =
      charFun (gaussianReal 0 t) (n:ℝ) := by
    unfold charFun
    apply integral_congr_ae
    filter_upwards with y
    have hI : inner ℝ y (n:ℝ) = y*(n:ℝ) := by
      change (n:ℝ)*y = _
      ring
    rw [hI]
  rw [hEq,charFun_gaussianReal]
  simp [ginibreCircleFourierHeatFactor,neg_div]

theorem ginibreCircleHeatEntry_fourier (t : ℝ≥0) (ht : 0<t) (x : A) (n : ℤ) :
    Integrable (fun y ↦ ginibreCircleHeatEntry t x y*χ n y) ν ∧
    (∫ y, ginibreCircleHeatEntry t x y*χ n y ∂ν) =
      ginibreCircleFourierHeatFactor t n*χ n x := by
  let p := ginibreCircleHeatKernel (2*Real.pi) t
  let h (y : A) : ℂ := ginibreCircleHeatEntry t x y*χ n y
  have hp : Measurable p := measurable_ginibreCircleHeatKernel t
  have hp₀ : ∀ a, p a < ⊤ := fun a ↦ lt_top_iff_ne_top.mpr (ginibreCircleHeatKernel_ne_top t ht a)
  have hP : (∫⁻ y, p (y-x) ∂ν)=1 := by
    rw [← lintegral_add_right_eq_self (μ := ν) (f := fun y ↦ p (y-x)) x]
    simp only [add_sub_cancel_right]
    exact lintegral_ginibreCircleHeatKernel t ht
  have hgm : Measurable (fun y ↦ p (y-x)) := hp.comp (measurable_id.sub measurable_const)
  have hG : Integrable (fun y ↦ (p (y-x)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hgm.aemeasurable (hP.symm ▸ ENNReal.one_ne_top)
  have hM : AEStronglyMeasurable h ν :=
    ((Complex.continuous_ofReal.measurable.comp hgm.ennreal_toReal).mul (χ n).continuous.measurable).aestronglyMeasurable
  refine ⟨hG.mono' hM (Filter.Eventually.of_forall fun y ↦ ?_),?_⟩
  · change ‖((p (y-x)).toReal:ℂ)*χ n y‖ ≤ (p (y-x)).toReal
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,
      fourier_apply,Circle.norm_coe,mul_one]
  · change (∫ y, h y ∂ν)=_
    rw [← integral_add_right_eq_self h x (μ := ν)]
    have he (y : A) : h (y+x) = ((p y).toReal • χ n y)*χ n x := by
      unfold h ginibreCircleHeatEntry p
      rw [add_sub_cancel_right,Complex.real_smul]
      have hχ : χ n (y+x)=χ n y*χ n x := by
        simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
      rw [hχ,mul_assoc]
    simp_rw [he]
    rw [integral_mul_const,← integral_withDensity_eq_integral_toReal_smul hp
      (Filter.Eventually.of_forall hp₀),← ginibreCircleHeatLaw_eq_kernel_withDensity t ht]
    rw [integral_ginibreCircleHeatLaw_fourier]

theorem integral_ginibreAlternatingCircleHeat_weylAlternant {k : ℕ} (t : ℝ≥0)
    (ht : 0<t) (n : Fin k → ℤ) (x : Fin k → A) :
    (∫ y : Fin k → A, ginibreAlternatingCircleHeat t x y*ginibreWeylAlternant n y
      ∂(Measure.pi fun _ : Fin k ↦ ν)) =
        (k.factorial:ℂ)*(∏ j, ginibreCircleFourierHeatFactor t (n j))*ginibreWeylAlternant n x := by
  let f (i : Fin k) (y : A) := ginibreCircleHeatEntry t (x i) y
  let g (j : Fin k) (y : A) := χ (n j) y
  have h := integral_ginibreAlternatingKernel_comp ν f g
    (fun i j ↦ (ginibreCircleHeatEntry_fourier t ht (x i) (n j)).1)
  have hL (y : Fin k → A) : (Matrix.of fun i j ↦ f j (y i)).det =
      ginibreAlternatingCircleHeat t x y := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [hL] at h
  have hR (i j : Fin k) : (∫ y, f i y*g j y ∂ν)=ginibreCircleFourierHeatFactor t (n j)*g j (x i) :=
    (ginibreCircleHeatEntry_fourier t ht (x i) (n j)).2
  simp_rw [hR] at h
  let B : Matrix (Fin k) (Fin k) ℂ := .of fun i j ↦ g j (x i)
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun j ↦ ginibreCircleFourierHeatFactor t (n j))
  have hR' : (Matrix.of fun (i j : Fin k) ↦ ginibreCircleFourierHeatFactor t (n j)*g j (x i))=
      B*D := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact mul_comm _ _
  rw [hR',Matrix.det_mul,Matrix.det_diagonal] at h
  change (∫ y : Fin k → A, ginibreAlternatingCircleHeat t x y*ginibreWeylAlternant n y
    ∂(Measure.pi fun _ : Fin k ↦ ν)) = _ at h
  rw [h]
  change _ = (k.factorial:ℂ)*(∏ j, ginibreCircleFourierHeatFactor t (n j))*B.det
  ring

end NHBandPoisson
