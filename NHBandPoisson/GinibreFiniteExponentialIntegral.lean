module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Averaging a finite sum of exponential functions with continuous coefficients preserves analyticity. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [TopologicalSpace Ω]

/-- A finite exponential sum whose coefficients vary continuously on the space of integration. -/
def GinibreFiniteExponentialSum (F : ℂ → Ω → ℂ) : Prop :=
  ∃ n : ℕ, ∃ a : Fin n → ℝ, ∃ c : Fin n → Ω → ℂ,
    (∀ j, Continuous (c j)) ∧ ∀ s ω, F s ω = ∑ j, Complex.exp (s*(a j:ℂ))*c j ω

theorem GinibreFiniteExponentialSum.of_fintype {I : Type*} [Fintype I]
    (a : I → ℝ) (c : I → Ω → ℂ) (hc : ∀ j, Continuous (c j)) :
    GinibreFiniteExponentialSum (fun s ω ↦ ∑ j, Complex.exp (s*(a j:ℂ))*c j ω) := by
  let e := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I,a ∘ e,c ∘ e,fun j ↦ hc (e j),fun s ω ↦
    (e.sum_comp (fun j ↦ Complex.exp (s*(a j:ℂ))*c j ω)).symm⟩

theorem GinibreFiniteExponentialSum.of_coefficient (c : Ω → ℂ) (hc : Continuous c) :
    GinibreFiniteExponentialSum (fun _ ↦ c) := by
  refine ⟨1,fun _ ↦ 0,fun _ ↦ c,fun _ ↦ hc,?_⟩
  intro s ω
  simp

theorem GinibreFiniteExponentialSum.add {F G : ℂ → Ω → ℂ}
    (hF : GinibreFiniteExponentialSum F) (hG : GinibreFiniteExponentialSum G) :
    GinibreFiniteExponentialSum (fun s ω ↦ F s ω + G s ω) := by
  obtain ⟨n,a,c,hc,h⟩ := hF
  obtain ⟨m,b,d,hd,h'⟩ := hG
  have he : (fun s ω ↦ F s ω + G s ω) = fun s ω ↦
      ∑ j : Fin n ⊕ Fin m, Complex.exp (s*((Sum.elim a b j : ℝ):ℂ)) * (Sum.elim c d j) ω := by
    funext s ω
    rw [h,h',Fintype.sum_sum_type]
    rfl
  rw [he]
  exact GinibreFiniteExponentialSum.of_fintype (Sum.elim a b) (Sum.elim c d) (Sum.rec hc hd)

theorem GinibreFiniteExponentialSum.mul {F G : ℂ → Ω → ℂ}
    (hF : GinibreFiniteExponentialSum F) (hG : GinibreFiniteExponentialSum G) :
    GinibreFiniteExponentialSum (fun s ω ↦ F s ω * G s ω) := by
  obtain ⟨n,a,c,hc,h⟩ := hF
  obtain ⟨m,b,d,hd,h'⟩ := hG
  have he : (fun s ω ↦ F s ω * G s ω) = fun s ω ↦
      ∑ j : Fin n × Fin m, Complex.exp (s*((a j.1+b j.2 : ℝ):ℂ)) * (c j.1 ω*d j.2 ω) := by
    funext s ω
    rw [h,h',Finset.sum_mul,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,Complex.ofReal_add,mul_add,Complex.exp_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  exact GinibreFiniteExponentialSum.of_fintype (fun j : Fin n × Fin m ↦ a j.1+b j.2)
    (fun j ω ↦ c j.1 ω*d j.2 ω) (fun j ↦ (hc j.1).mul (hd j.2))

theorem GinibreFiniteExponentialSum.eval_mvPolynomial {V : Type*}
    (f : V → ℂ → Ω → ℂ) (hf : ∀ v, GinibreFiniteExponentialSum (f v))
    (P : MvPolynomial V ℂ) :
    GinibreFiniteExponentialSum (fun s ω ↦ MvPolynomial.eval (fun i ↦ f i s ω) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using
      (GinibreFiniteExponentialSum.of_coefficient (Ω := Ω) (fun _ ↦ a) continuous_const)
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (hf i)

theorem GinibreFiniteExponentialSum.analytic_integral
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : ℂ → Ω → ℂ}
    (hF : GinibreFiniteExponentialSum F) :
    AnalyticOnNhd ℂ (fun s ↦ ∫ ω, F s ω ∂μ) univ := by
  obtain ⟨n,a,c,hc,h⟩ := hF
  have hI (j : Fin n) : Integrable (c j) μ :=
    (hc j).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hEq : (fun s ↦ ∫ ω, F s ω ∂μ) =
      (fun s ↦ ∑ j, Complex.exp (s*(a j:ℂ))*(∫ ω, c j ω ∂μ)) := by
    funext s
    simp_rw [h]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun j _ ↦ (hI j).const_mul _
  rw [hEq]
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  exact Differentiable.fun_sum (fun j _ ↦
    (Complex.differentiable_exp.comp (differentiable_id.mul_const _)).mul_const _)

theorem eq_const_of_analyticOnNhd_imaginaryAxis
    (f : ℂ → ℂ) (hF : AnalyticOnNhd ℂ f univ) (c : ℂ)
    (h : ∀ t : ℝ, f ((t:ℂ)*Complex.I) = c) (z : ℂ) : f z = c := by
  have hClosure : (0:ℂ) ∈ closure ({z | f z = c} \ ({0} : Set ℂ)) := by
    apply Metric.mem_closure_iff.mpr
    intro r hr
    let w : ℂ := ((r/2:ℝ):ℂ)*Complex.I
    have hw : ‖w‖ = r/2 := by
      simp [w,Complex.norm_real,hr.le]
    have hn : w ≠ 0 := by intro hz; rw [hz,norm_zero] at hw; linarith
    refine ⟨w,⟨h (r/2),hn⟩,?_⟩
    simp only [dist_zero_left,hw]
    linarith
  exact hF.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const isPreconnected_univ
    (mem_univ 0) hClosure (mem_univ z)

end NHBandPoisson
