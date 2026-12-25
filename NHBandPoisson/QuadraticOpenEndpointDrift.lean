module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.ComplexMGF

/-! The exponential endpoint tilt of the quadratic open-path
approximation gives the drift calculation in Section 1.3. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson

theorem gaussianReal_tilted_linear (m p : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).tilted (fun x : ℝ ↦ p*x) =
      gaussianReal (m+p*(v:ℝ)) v := by
  let μ := gaussianReal m v
  let ν := μ.tilted (fun x : ℝ ↦ p*x)
  let Q := gaussianReal (m+p*(v:ℝ)) v
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (integrable_exp_mul_gaussianReal p)
  let _ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hM : mgf id ν = mgf id Q := by
    funext t
    change (∫ x : ℝ, Real.exp (t*x) ∂ν) = mgf id Q t
    have hI := integral_tilted_mul_eq_mgf (μ:=μ) (X:=id) (t:=p)
      (fun x : ℝ ↦ Real.exp (t*x))
    change (∫ x : ℝ, Real.exp (t*x) ∂ν) =
      ∫ x : ℝ, (Real.exp (p*x)/mgf id μ p)*Real.exp (t*x) ∂μ at hI
    rw [hI]
    have he (x : ℝ) :
        (Real.exp (p*x)/mgf id μ p)*Real.exp (t*x) = Real.exp ((p+t)*x)/mgf id μ p := by
      rw [div_mul_eq_mul_div,← Real.exp_add]
      congr 2
      ring
    simp_rw [he,integral_div]
    change mgf id μ (p+t)/mgf id μ p = mgf id Q t
    simp only [μ,Q,mgf_id_gaussianReal]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hE := eqOn_complexMGF_of_mgf (μ:=Q) (μ':=ν) hM.symm
  change ν = Q
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  have hz : z ∈ {z : ℂ | z.re ∈ interior (integrableExpSet id Q)} := by
    simp only [Q,integrableExpSet_id_gaussianReal,interior_univ,mem_univ,mem_setOf_eq]
  exact (hE hz).symm

def quadraticOpenEndpointVariance (q W : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (3*((n-1:ℕ):ℝ)/(2*W*(1-q)))

theorem coe_quadraticOpenEndpointVariance {q W : ℝ} (hq : q < 1) (hW : 0 < W) (n : ℕ) :
    (quadraticOpenEndpointVariance q W n : ℝ) = 3*((n-1:ℕ):ℝ)/(2*W*(1-q)) := by
  unfold quadraticOpenEndpointVariance
  exact Real.coe_toNNReal _ (div_nonneg (by positivity) (by positivity : 0 ≤ 2*W*(1-q)))

/-- The endpoint log-mass ratio in the quadratic model after the
terminal deletion tilt exp(S/2). -/
def quadraticOpenEndpointDriftLaw (q W : ℝ) (n : ℕ) : Measure ℝ :=
  (gaussianReal 0 (quadraticOpenEndpointVariance q W n)).tilted (fun s : ℝ ↦ s/2)

theorem quadraticOpenEndpointDriftLaw_eq_gaussian (q W : ℝ) (n : ℕ) :
    let v := quadraticOpenEndpointVariance q W n
    quadraticOpenEndpointDriftLaw q W n = gaussianReal ((v:ℝ)/2) v := by
  intro v
  have h := gaussianReal_tilted_linear 0 (1/2) v
  simpa only [quadraticOpenEndpointDriftLaw,v,zero_add,one_div,div_eq_mul_inv,one_mul,mul_comm] using h

theorem integral_exp_neg_quadraticOpenEndpointDriftLaw (q W p : ℝ) (n : ℕ) :
    let v := quadraticOpenEndpointVariance q W n
    (∫ s : ℝ, Real.exp (-p*s) ∂quadraticOpenEndpointDriftLaw q W n) =
      Real.exp (-p*(1-p)*(v:ℝ)/2) := by
  intro v
  rw [quadraticOpenEndpointDriftLaw_eq_gaussian]
  change mgf id (gaussianReal ((v:ℝ)/2) v) (-p) = _
  rw [mgf_id_gaussianReal]
  congr 1
  ring

theorem integral_exp_neg_quadraticOpenEndpointDriftLaw_three_quarters
    {q W : ℝ} (hq : q < 1) (hW : 0 < W) (n : ℕ) :
    (∫ s : ℝ, Real.exp (-(3/4)*s) ∂quadraticOpenEndpointDriftLaw q W n) =
      Real.exp (-(9/64)*((n-1:ℕ):ℝ)/(W*(1-q))) := by
  rw [integral_exp_neg_quadraticOpenEndpointDriftLaw,coe_quadraticOpenEndpointVariance hq hW]
  congr 1
  field_simp [hW.ne',(sub_pos.mpr hq).ne']
  ring

end NHBandPoisson
