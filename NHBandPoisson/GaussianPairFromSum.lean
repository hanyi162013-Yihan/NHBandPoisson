module

public import NHBandPoisson.WeakConvergenceVaryingReadout
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! If a linear combination with an independent Gaussian converges
to a Gaussian, its independent residual is recovered by division of
characteristic functions. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace NHBandPoisson

def centeredGaussianProbability (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 v,inferInstance⟩

def gaussianPairFromSum (v : ℝ≥0) (a : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  ((centeredGaussianProbability v).prod
    (centeredGaussianProbability ((v:ℝ)*(1-a^2)).toNNReal)).map
    (fun p ↦ (p.1,a*p.1+p.2))

theorem charFun_map_linearAdd_prod (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (a t : ℝ) :
    charFun ((P.prod Q).map (fun p : ℝ × ℝ ↦ a*p.1+p.2)) t =
      charFun P (a*t)*charFun Q t := by
  let F (p : ℝ × ℝ) := a*p.1+p.2
  have hF : Measurable F := ((continuous_fst.const_mul a).add continuous_snd).measurable
  have hExp (s : ℝ) : Measurable (fun x : ℝ ↦ Complex.exp ((s:ℂ)*(x:ℂ)*Complex.I)) := by
    fun_prop
  change charFun ((P.prod Q).map F) t = _
  simp_rw [charFun_apply_real]
  rw [integral_map hF.aemeasurable (hExp t).aestronglyMeasurable]
  have h (p : ℝ × ℝ) : Complex.exp ((t:ℂ)*(F p:ℂ)*Complex.I) =
    Complex.exp (((a*t:ℝ):ℂ)*(p.1:ℂ)*Complex.I)*Complex.exp ((t:ℂ)*(p.2:ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [F]
    push_cast
    ring
  simp_rw [h]
  exact integral_prod_mul (μ := P) (ν := Q)
    (fun x : ℝ ↦ Complex.exp (((a*t:ℝ):ℂ)*(x:ℂ)*Complex.I))
    (fun x : ℝ ↦ Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I))

theorem charFun_gaussianReal_zero_div (v : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) (t : ℝ) :
    charFun (gaussianReal 0 v) t / charFun (gaussianReal 0 v) (a*t) =
      charFun (gaussianReal 0 ((v:ℝ)*(1-a^2)).toNNReal) t := by
  have hA : a^2 ≤ 1 := by
    rw [← sq_abs a]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hv : 0 ≤ (v:ℝ)*(1-a^2) := mul_nonneg v.coe_nonneg (sub_nonneg.mpr hA)
  have hV : (↑(((v:ℝ)*(1-a^2)).toNNReal) : ℂ) = (v:ℂ)*(1-(a:ℂ)^2) := by
    exact_mod_cast (Real.coe_toNNReal _ hv)
  rw [charFun_gaussianReal,charFun_gaussianReal,charFun_gaussianReal,← Complex.exp_sub,hV]
  congr 1
  push_cast
  ring

theorem tendsto_residual_of_gaussianSum
    (v : ℝ≥0) {a : ℕ → ℝ} {b : ℝ} (hA : Tendsto a atTop (𝓝 b)) (hB : |b| ≤ 1)
    (R : ℕ → ProbabilityMeasure ℝ)
    (hSum : Tendsto (fun n ↦ ((centeredGaussianProbability v).prod (R n)).map
      (fun p : ℝ × ℝ ↦ a n*p.1+p.2)) atTop (𝓝 (centeredGaussianProbability v))) :
    Tendsto R atTop (𝓝 (centeredGaussianProbability ((v:ℝ)*(1-b^2)).toNNReal)) := by
  let γ := gaussianReal 0 v
  let Q (n : ℕ) := ((centeredGaussianProbability v).prod (R n)).map
    (fun p : ℝ × ℝ ↦ a n*p.1+p.2)
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hNum : Tendsto (fun n ↦ charFun (Q n : Measure ℝ) t) atTop (𝓝 (charFun γ t)) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hSum t
  have hC : Continuous (charFun γ) := by
    change Continuous (fun t : ℝ ↦ charFun (gaussianReal 0 v) t)
    simp_rw [charFun_gaussianReal]
    fun_prop
  have hDen : Tendsto (fun n ↦ charFun γ (a n*t)) atTop (𝓝 (charFun γ (b*t))) :=
    (hC.tendsto _).comp (hA.mul_const t)
  have hNe (x : ℝ) : charFun γ x ≠ 0 := by
    unfold γ
    rw [charFun_gaussianReal]
    exact Complex.exp_ne_zero _
  have h := hNum.div hDen (hNe _)
  rw [show charFun γ t / charFun γ (b*t) =
    charFun (gaussianReal 0 ((v:ℝ)*(1-b^2)).toNNReal) t from charFun_gaussianReal_zero_div v hB t] at h
  refine h.congr fun n ↦ ?_
  change charFun ((γ.prod (R n : Measure ℝ)).map (fun p : ℝ × ℝ ↦ a n*p.1+p.2)) t /
    charFun γ (a n*t) = charFun (R n : Measure ℝ) t
  rw [charFun_map_linearAdd_prod,mul_comm,mul_div_cancel_right₀ _ (hNe _)]

theorem tendsto_gaussianPair_of_gaussianSum
    (v : ℝ≥0) {a : ℕ → ℝ} {b : ℝ} (hA : Tendsto a atTop (𝓝 b)) (hB : |b| ≤ 1)
    (R : ℕ → ProbabilityMeasure ℝ)
    (hSum : Tendsto (fun n ↦ ((centeredGaussianProbability v).prod (R n)).map
      (fun p : ℝ × ℝ ↦ a n*p.1+p.2)) atTop (𝓝 (centeredGaussianProbability v))) :
    Tendsto (fun n ↦ ((centeredGaussianProbability v).prod (R n)).map
      (fun p : ℝ × ℝ ↦ (p.1,a n*p.1+p.2))) atTop (𝓝 (gaussianPairFromSum v b)) := by
  let γ := centeredGaussianProbability v
  let S := centeredGaussianProbability ((v:ℝ)*(1-b^2)).toNNReal
  have h := tendsto_residual_of_gaussianSum v hA hB R hSum
  have hP : Tendsto (fun n ↦ γ.prod (R n)) atTop (𝓝 (γ.prod S)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h)
  have hCont (u : ℝ) : Continuous (fun p : ℝ × ℝ ↦ (p.1,u*p.1+p.2)) := by fun_prop
  apply tendsto_probabilityMeasure_map_of_varying_readout hP _ (fun n ↦ (hCont (a n)).measurable)
    _ (hCont b)
  intro ψ hψ x x₀ hx
  have hF := continuous_fst.continuousAt.tendsto.comp hx
  have hS := continuous_snd.continuousAt.tendsto.comp hx
  exact hF.prodMk_nhds (((hA.comp hψ).mul hF).add hS)


theorem gaussianPairFromSum_zero (v : ℝ≥0) :
    gaussianPairFromSum v 0 = (centeredGaussianProbability v).prod (centeredGaussianProbability v) := by
  unfold gaussianPairFromSum
  simp only [zero_pow (show (2:ℕ) ≠ 0 by decide),sub_zero,mul_one,Real.toNNReal_coe]
  apply ProbabilityMeasure.toMeasure_injective
  let P := (centeredGaussianProbability v : Measure ℝ)
  change (P.prod P).map (fun p : ℝ × ℝ ↦ (p.1,0*p.1+p.2)) = P.prod P
  rw [show (fun p : ℝ × ℝ ↦ (p.1,0*p.1+p.2)) = id by funext p; simp,Measure.map_id]

end NHBandPoisson
