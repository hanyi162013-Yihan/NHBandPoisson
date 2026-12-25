module

public import NHBandPoisson.GaussianFourthMoment
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Polarizing the scalar fourth Gaussian moment gives the three
pairings for an ordinary quartic monomial. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "E" => EuclideanSpace ℝ I

set_option maxHeartbeats 6500000 in
theorem integrable_and_integral_sq_mul_sq_multivariateGaussian_zero
    (K : Matrix I I ℝ) (f g : E→L[ℝ]ℝ) :
    let μ := multivariateGaussian (0:E) K
    Integrable (fun x ↦ (f x)^2*(g x)^2) μ ∧
      (∫ x,(f x)^2*(g x)^2 ∂μ)=variance (fun x ↦ f x) μ*variance (fun x ↦ g x) μ+
        2*(cov[fun x ↦ f x,fun x ↦ g x;μ])^2 := by
  intro μ
  have hG (L : E→L[ℝ]ℝ) : HasGaussianLaw (fun x : E ↦ L x) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun L
  have hMean (L : E→L[ℝ]ℝ) : (∫ x,L x ∂μ)=0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id,integral_id_multivariateGaussian,map_zero]
  have hFourth (L : E→L[ℝ]ℝ) := integral_four_of_hasGaussianLaw_mean_zero (hG L) (hMean L)
  have hPow (L : E→L[ℝ]ℝ) := integrable_four_of_hasGaussianLaw (hG L)
  have h₂ (L : E→L[ℝ]ℝ) : MemLp (fun x : E ↦ L x) 2 μ := (hG L).memLp (by norm_num)
  have hSq (L : E→L[ℝ]ℝ) : MemLp (fun x : E ↦ (L x)^2) 2 μ :=
    (memLp_two_iff_integrable_sq (L.continuous.pow 2).aestronglyMeasurable).mpr
      ((hPow L).congr (ae_of_all _ fun x ↦ by change (L x)^4=((L x)^2)^2; ring))
  have hI : Integrable (fun x ↦ (f x)^2*(g x)^2) μ := (hSq f).integrable_mul (hSq g)
  refine ⟨hI,?_⟩
  let X (x : E) := f x
  let Y (x : E) := g x
  let J := ∫ x,(X x)^2*(Y x)^2 ∂μ
  have hA (x : E) : ((f+g) x)^4+((f-g) x)^4=
      (2*(X x)^4+2*(Y x)^4)+12*((X x)^2*(Y x)^2) := by
    simp only [add_apply,sub_apply,X,Y]
    ring
  have h := congrArg (fun F : E→ℝ ↦ ∫ x,F x ∂μ) (funext hA)
  erw [integral_add (hPow (f+g)) (hPow (f-g)),
    integral_add (((hPow f).const_mul (2:ℝ)).add ((hPow g).const_mul (2:ℝ))) (hI.const_mul (12:ℝ)),
    integral_add ((hPow f).const_mul (2:ℝ)) ((hPow g).const_mul (2:ℝ)),
    integral_const_mul,integral_const_mul,integral_const_mul,hFourth,hFourth,hFourth,hFourth] at h
  have hAdd : variance (fun x : E ↦ (f+g) x) μ =
      variance X μ+2*cov[X,Y;μ]+variance Y μ :=
    variance_add (h₂ f) (h₂ g)
  have hSub : variance (fun x : E ↦ (f-g) x) μ =
      variance X μ-2*cov[X,Y;μ]+variance Y μ :=
    variance_sub (h₂ f) (h₂ g)
  rw [hAdd,hSub] at h
  change J=variance X μ*variance Y μ+2*(cov[X,Y;μ])^2
  nlinarith only [h]

set_option maxHeartbeats 6800000 in
theorem integrable_and_integral_four_linear_multivariateGaussian_zero
    (K : Matrix I I ℝ) (f g u v : E→L[ℝ]ℝ) :
    let μ := multivariateGaussian (0:E) K
    Integrable (fun x ↦ f x*g x*u x*v x) μ ∧
      (∫ x,f x*g x*u x*v x ∂μ)=
        cov[fun x ↦ f x,fun x ↦ g x;μ]*cov[fun x ↦ u x,fun x ↦ v x;μ]+
        cov[fun x ↦ f x,fun x ↦ u x;μ]*cov[fun x ↦ g x,fun x ↦ v x;μ]+
        cov[fun x ↦ f x,fun x ↦ v x;μ]*cov[fun x ↦ g x,fun x ↦ u x;μ] := by
  intro μ
  let A (p q : E→L[ℝ]ℝ) (x : E) := (p x)^2*(q x)^2
  let C (p q : E→L[ℝ]ℝ) := cov[fun x ↦ p x,fun x ↦ q x;μ]
  let V (p : E→L[ℝ]ℝ) := variance (fun x ↦ p x) μ
  have hA (p q : E→L[ℝ]ℝ) : Integrable (A p q) μ ∧ (∫ x,A p q x ∂μ)=V p*V q+2*(C p q)^2 :=
    integrable_and_integral_sq_mul_sq_multivariateGaussian_zero K p q
  let P := f+g
  let M := f-g
  let Q := u+v
  let N := u-v
  let F (x : E) := A P Q x-A P N x-A M Q x+A M N x
  have hPoint (x : E) : f x*g x*u x*v x=(1/16:ℝ)*F x := by
    simp only [F,A,P,M,Q,N,add_apply,sub_apply]
    ring
  have hFI : Integrable F μ :=
    ((((hA P Q).1.sub (hA P N).1).sub (hA M Q).1).add (hA M N).1)
  refine ⟨(hFI.const_mul _).congr (ae_of_all _ fun x ↦ (hPoint x).symm),?_⟩
  have hL (p : E→L[ℝ]ℝ) : MemLp (fun x : E ↦ p x) 2 μ :=
    (IsGaussian.hasGaussianLaw_id.map_fun p).memLp (by norm_num)
  have hAdd (p q : E→L[ℝ]ℝ) : V (p+q)=V p+2*C p q+V q := variance_add (hL p) (hL q)
  have hSub (p q : E→L[ℝ]ℝ) : V (p-q)=V p-2*C p q+V q := variance_sub (hL p) (hL q)
  have hCL (p q s : E→L[ℝ]ℝ) : C (p+q) s=C p s+C q s :=
    covariance_add_left (hL p) (hL q) (hL s)
  have hCR (p q s : E→L[ℝ]ℝ) : C p (q+s)=C p q+C p s :=
    covariance_add_right (hL p) (hL q) (hL s)
  have hCSL (p q s : E→L[ℝ]ℝ) : C (p-q) s=C p s-C q s :=
    covariance_sub_left (hL p) (hL q) (hL s)
  have hCSR (p q s : E→L[ℝ]ℝ) : C p (q-s)=C p q-C p s :=
    covariance_sub_right (hL p) (hL q) (hL s)
  change (∫ x,f x*g x*u x*v x ∂μ)=C f g*C u v+C f u*C g v+C f v*C g u
  simp_rw [hPoint,integral_const_mul]
  unfold F
  erw [integral_add (((hA P Q).1.sub (hA P N).1).sub (hA M Q).1) (hA M N).1,
    integral_sub ((hA P Q).1.sub (hA P N).1) (hA M Q).1,integral_sub (hA P Q).1 (hA P N).1,
    (hA P Q).2,(hA P N).2,(hA M Q).2,(hA M N).2]
  simp only [P,Q,M,N,hAdd,hSub,hCL,hCR,hCSL,hCSR]
  ring

theorem integral_four_coordinates_multivariateGaussian_zero
    (K : Matrix I I ℝ) (hK : K.PosSemidef) (i j r s : I) :
    (∫ x : E,x i*x j*x r*x s ∂multivariateGaussian 0 K)=
      K i j*K r s+K i r*K j s+K i s*K j r := by
  let p (a : I) : E→L[ℝ]ℝ := EuclideanSpace.proj a
  have h := (integrable_and_integral_four_linear_multivariateGaussian_zero K (p i) (p j) (p r) (p s)).2
  change (∫ x : E,x i*x j*x r*x s ∂multivariateGaussian 0 K)=_ at h
  have hC (a b : I) : cov[fun x : E ↦ p a x,fun x : E ↦ p b x;multivariateGaussian 0 K]=K a b :=
    covariance_eval_multivariateGaussian hK a b
  simpa only [hC] using h

end NHBandPoisson
