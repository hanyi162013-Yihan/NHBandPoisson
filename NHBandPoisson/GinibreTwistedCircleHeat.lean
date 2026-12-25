module

public import NHBandPoisson.GinibreCircleHeatFourier
public import Mathlib.MeasureTheory.Group.Convolution

/-! Twisting by a real frequency shifts the circle heat spectrum.
The half-integer twist supplies the frequencies for the even-rank
alternating kernel. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace NHBandPoisson

local notation "A" => AddCircle (2*Real.pi)
local notation "χ" => (@fourier (2*Real.pi))

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def ginibreCircleHeatTwist (a u : ℝ) : ℂ :=
  Complex.exp (Complex.I*(-(a:ℂ))*(u:ℂ))

theorem continuous_ginibreCircleHeatTwist (a : ℝ) : Continuous (ginibreCircleHeatTwist a) := by
  unfold ginibreCircleHeatTwist
  fun_prop

@[simp] theorem norm_ginibreCircleHeatTwist (a u : ℝ) :
    ‖ginibreCircleHeatTwist a u‖=1 := by
  unfold ginibreCircleHeatTwist
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem ginibreCircleHeatTwist_add (a u v : ℝ) :
    ginibreCircleHeatTwist a (u+v)=ginibreCircleHeatTwist a u*ginibreCircleHeatTwist a v := by
  unfold ginibreCircleHeatTwist
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

def ginibreTwistedCircleHeat (t : ℝ≥0) (a : ℝ) (f : C(A,ℂ)) (x : A) : ℂ :=
  ∫ u : ℝ, ginibreCircleHeatTwist a u*f (x+(u:A)) ∂gaussianReal 0 t

theorem integral_ginibreTwistedCircleHeat_comp (s t : ℝ≥0) (a : ℝ) (f : C(A,ℂ)) (x : A) :
    (∫ u : ℝ, ginibreCircleHeatTwist a u*ginibreTwistedCircleHeat t a f (x+(u:A))
      ∂gaussianReal 0 s) = ginibreTwistedCircleHeat (s+t) a f x := by
  let g (u : ℝ) : ℂ := ginibreCircleHeatTwist a u*f (x+(u:A))
  let μ := gaussianReal 0 s
  let ν := gaussianReal 0 t
  have hg : Continuous g := (continuous_ginibreCircleHeatTwist a).mul
    (f.continuous.comp (continuous_const.add (AddCircle.continuous_mk' _)))
  have hAdd : Continuous (fun p : ℝ × ℝ ↦ p.1+p.2) := continuous_fst.add continuous_snd
  have hI : Integrable (fun p : ℝ × ℝ ↦ g (p.1+p.2)) (μ.prod ν) := by
    refine (integrable_const (‖f‖:ℝ)).mono' (hg.comp hAdd).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      simp only [g,norm_mul,norm_ginibreCircleHeatTwist,one_mul]
      exact f.norm_coe_le_norm _
  have hG (u v : ℝ) : g (u+v)=
      ginibreCircleHeatTwist a u*(ginibreCircleHeatTwist a v*f ((x+(u:A))+(v:A))) := by
    unfold g
    rw [ginibreCircleHeatTwist_add,AddCircle.coe_add,add_assoc,mul_assoc]
  have hSum : μ ∗ ν = gaussianReal 0 (s+t) := by
    dsimp only [μ,ν]
    rw [gaussianReal_conv_gaussianReal,zero_add]
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ, g (u+v) ∂ν ∂μ := by
      simp_rw [hG,integral_const_mul]
      rfl
    _ = ∫ p : ℝ × ℝ, g (p.1+p.2) ∂μ.prod ν := (integral_prod _ hI).symm
    _ = ∫ u : ℝ, g u ∂(μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1+p.2) :=
      (integral_map hAdd.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by
      change (∫ u : ℝ, g u ∂(μ ∗ ν)) = _
      rw [hSum]
      rfl

theorem ginibreTwistedCircleHeat_fourier (t : ℝ≥0) (a : ℝ) (n : ℤ) (x : A) :
    ginibreTwistedCircleHeat t a (χ n) x =
      Complex.exp (-(t:ℝ)*(n-(a:ℂ))^2/2)*χ n x := by
  have hχ (u : ℝ) : χ n (x+(u:A)) = χ n x*χ n (u:A) := by
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  have hExp (u : ℝ) : χ n (u:A) = Complex.exp (Complex.I*(n:ℂ)*(u:ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]
  have hPhase (u : ℝ) : ginibreCircleHeatTwist a u*χ n (x+(u:A)) =
      Complex.exp ((((u*((n:ℝ)-a)):ℝ):ℂ)*Complex.I)*χ n x := by
    rw [hχ,hExp,mul_left_comm,ginibreCircleHeatTwist,← Complex.exp_add,mul_comm (χ n x)]
    congr 2
    push_cast
    ring
  simp_rw [ginibreTwistedCircleHeat,hPhase,integral_mul_const]
  have hChar : (∫ u : ℝ, Complex.exp ((((u*((n:ℝ)-a)):ℝ):ℂ)*Complex.I) ∂gaussianReal 0 t) =
      charFun (gaussianReal 0 t) ((n:ℝ)-a) := by
    unfold charFun
    apply integral_congr_ae
    filter_upwards with u
    have hI : inner ℝ u ((n:ℝ)-a) = u*((n:ℝ)-a) := by
      change ((n:ℝ)-a)*u = _
      ring
    rw [hI]
  rw [hChar,charFun_gaussianReal]
  simp only [Complex.ofReal_sub,Complex.ofReal_intCast,Complex.ofReal_zero,mul_zero]
  congr 2
  ring

end NHBandPoisson
