module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Pi
public import NHBandPoisson.PoissonCountMean

/-! The one-cell coupling for the Poisson endpoint controls the
expected absolute count discrepancy. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators

namespace NHBandPoisson

/-- Match each positive Poisson outcome with a success and split the
zero atom so that the success probability is exactly `p`. -/
def crossoverBernoulliPoissonCountCoupling (p : unitInterval) : Measure (ℕ × ℕ) :=
  let u : ℝ := p
  let Q := poissonMeasure (unitInterval.toNNReal p)
  let C := (Q.restrict ({0}ᶜ : Set ℕ)).map (fun n ↦ (1,n))
  let A := ENNReal.ofReal (1-u) • Measure.dirac (0,0)
  let B := ENNReal.ofReal (u-(1-Real.exp (-u))) • Measure.dirac (1,0)
  C+A+B

theorem crossoverBernoulliPoissonCountCoupling_spec (p : unitInterval) :
    let γ := crossoverBernoulliPoissonCountCoupling p
    γ.map Prod.fst=bernoulliMeasure (1:ℕ) 0 p ∧
      γ.map Prod.snd=poissonMeasure (unitInterval.toNNReal p) ∧
      Integrable (fun x ↦ |(x.1:ℝ)-(x.2:ℝ)|) γ ∧
      (∫ x, |(x.1:ℝ)-(x.2:ℝ)| ∂γ)≤(p:ℝ)^2 := by
  let u : ℝ := p
  let Q := poissonMeasure (unitInterval.toNNReal p)
  let S : Set ℕ := {0}ᶜ
  let r := 1-Real.exp (-u)
  let ℓ := u-r
  let C := (Q.restrict S).map (fun n ↦ (1,n))
  let A := ENNReal.ofReal (1-u) • Measure.dirac (0,0)
  let B := ENNReal.ofReal ℓ • Measure.dirac (1,0)
  let γ := C+A+B
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hu : 0≤u := p.property.1
  have hu' : u≤1 := p.property.2
  have h₀ : Q.real {0}=Real.exp (-u) := by unfold Q; rw [poissonMeasure_real_singleton]; simp [u]
  have hp₀ : Q {0}=ENNReal.ofReal (Real.exp (-u)) := by
    rw [← h₀,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpS : Q.real S=r := by
    unfold S r
    rw [measureReal_compl (measurableSet_singleton _),probReal_univ,h₀]
  have hr : 0≤r := hpS ▸ measureReal_nonneg
  have hpS' : Q S=ENNReal.ofReal r := by
    rw [← hpS,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hℓ : 0≤ℓ := by
    unfold ℓ r
    linarith only [Real.add_one_le_exp (-u)]
  have hℓ' : ℓ≤u^2/2 := by
    let g (x : ℝ) := 1-x+x^2/2-Real.exp (-x)
    have hg (x : ℝ) : HasDerivAt g (-1+x+Real.exp (-x)) x := by
      have hEx := (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
      have h := (((hasDerivAt_const x (c:=1)).sub (hasDerivAt_id x)).add
        (((hasDerivAt_id x).pow 2).div_const 2)).sub hEx
      convert h using 1
      · funext y
        simp only [g,Function.comp_def,id_eq,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
      · simp only [Function.comp_def,id_eq]
        ring
    have hMono := monotone_of_deriv_nonneg (fun x ↦ (hg x).differentiableAt)
      (fun x ↦ by rw [(hg x).deriv]; linarith only [Real.add_one_le_exp (-x)])
    have h := hMono hu
    have h0 : g 0=0 := by norm_num [g]
    rw [h0] at h
    unfold g at h
    unfold ℓ r
    linarith only [h]
  have hMassOne : ENNReal.ofReal r+ENNReal.ofReal ℓ=ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_add hr hℓ]
    congr 1
    unfold ℓ
    ring
  have hMassZero : ENNReal.ofReal (1-u)+ENNReal.ofReal ℓ=Q {0} := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hu') hℓ,hp₀]
    congr 1
    unfold ℓ r
    ring
  have hMapC₁ : C.map Prod.fst=ENNReal.ofReal r • Measure.dirac 1 := by
    unfold C
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    change (Q.restrict S).map (fun _ ↦ (1:ℕ))=_
    rw [Measure.map_const,Measure.restrict_apply_univ,hpS']
  have hMapC₂ : C.map Prod.snd=Q.restrict S := by
    unfold C
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    exact Measure.map_id
  have hFst : Measurable (Prod.fst : ℕ×ℕ → ℕ) := measurable_of_countable _
  have hSnd : Measurable (Prod.snd : ℕ×ℕ → ℕ) := measurable_of_countable _
  change γ.map Prod.fst=_ ∧ γ.map Prod.snd=_ ∧ _
  refine ⟨?_,?_,?_⟩
  · unfold γ A B
    simp only [Measure.map_add _ _ hFst,Measure.map_smul _ hFst.aemeasurable,
      Measure.map_dirac' hFst,hMapC₁]
    rw [add_right_comm,← add_smul,hMassOne,bernoulliMeasure_def]
    change ENNReal.ofReal (p:ℝ) • Measure.dirac 1+ENNReal.ofReal (1-(p:ℝ)) • Measure.dirac 0=
      ((unitInterval.toNNReal p:ℝ≥0∞) • Measure.dirac 1+
        (unitInterval.toNNReal (unitInterval.symm p):ℝ≥0∞) • Measure.dirac 0)
    have hP : ENNReal.ofReal (p:ℝ)=(unitInterval.toNNReal p:ℝ≥0∞) := by
      rw [← unitInterval.coe_toNNReal p,ENNReal.ofReal_coe_nnreal]
    have hPc : ENNReal.ofReal (1-(p:ℝ))=(unitInterval.toNNReal (unitInterval.symm p):ℝ≥0∞) := by
      rw [← unitInterval.coe_symm_eq,← unitInterval.coe_toNNReal (unitInterval.symm p),ENNReal.ofReal_coe_nnreal]
    rw [hP,hPc]
  · unfold γ A B
    simp only [Measure.map_add _ _ hSnd,Measure.map_smul _ hSnd.aemeasurable,
      Measure.map_dirac' hSnd,hMapC₂]
    rw [add_assoc,← add_smul,hMassZero,← Measure.restrict_singleton]
    exact Measure.restrict_compl_add_restrict (measurableSet_singleton _)
  let d (x : ℕ×ℕ) : ℝ := |(x.1:ℝ)-(x.2:ℝ)|
  let g (n : ℕ) := (1,n)
  have hg : Measurable g := measurable_of_countable _
  have hd : Measurable d := measurable_of_countable _
  have hμ : Integrable (fun n : ℕ ↦ (n:ℝ)) Q := integrable_poissonCount (unitInterval.toNNReal p)
  have hIntC : Integrable d C := by
    apply (integrable_map_measure hd.aestronglyMeasurable hg.aemeasurable).mpr
    simpa only [Function.comp_def,d,g,Nat.cast_one,Pi.sub_apply] using
      (((integrable_const (1:ℝ)).sub (hμ.restrict (s:=S))).abs)
  have hIntA : Integrable d A := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hIntB : Integrable d B := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hMean : (∫ n in S, (n:ℝ) ∂Q)=u := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simpa only [Q,u,unitInterval.coe_toNNReal] using integral_poissonCount (unitInterval.toNNReal p)
    · intro n hn
      have hz : n=0 := by simpa only [S,Set.mem_compl_iff,Set.mem_singleton_iff,not_not] using hn
      simp [hz]
  have hCost : (∫ x, d x ∂C)=ℓ := by
    unfold C
    rw [integral_map hg.aemeasurable hd.aestronglyMeasurable]
    calc
      _ = ∫ n in S, (n:ℝ)-1 ∂Q := by
        apply setIntegral_congr_fun hS
        intro n hn
        have hn₀ : n≠0 := hn
        have hN : 1≤(n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₀
        simp only [d,g,Nat.cast_one]
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hN)]
      _ = ℓ := by rw [integral_sub hμ.restrict (integrable_const _),hMean,integral_const,
        measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]; exact congrArg (u-·) hpS
  refine ⟨(hIntC.add_measure hIntA).add_measure hIntB,?_⟩
  change (∫ x, d x ∂γ)≤_
  unfold γ
  rw [integral_add_measure (hIntC.add_measure hIntA) hIntB,integral_add_measure hIntC hIntA,hCost]
  unfold A B
  rw [integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac]
  simp only [d,Nat.cast_zero,Nat.cast_one,sub_zero,abs_zero,abs_one,smul_eq_mul,mul_one,
    ENNReal.toReal_ofReal hℓ]
  linarith only [hℓ']

theorem exists_crossoverBernoulliPoisson_countCoupling (p : unitInterval) :
    ∃ γ : Measure (ℕ×ℕ), γ.map Prod.fst=bernoulliMeasure (1:ℕ) 0 p ∧
      γ.map Prod.snd=poissonMeasure (unitInterval.toNNReal p) ∧
      Integrable (fun x ↦ |(x.1:ℝ)-(x.2:ℝ)|) γ ∧
      (∫ x, |(x.1:ℝ)-(x.2:ℝ)| ∂γ)≤(p:ℝ)^2 :=
  ⟨crossoverBernoulliPoissonCountCoupling p,crossoverBernoulliPoissonCountCoupling_spec p⟩

theorem exists_crossoverBernoulliPoisson_productCoupling {J : Type*} [Fintype J]
    (p : J → unitInterval) :
    ∃ γ : Measure (J → ℕ×ℕ),
      γ.map (fun x i ↦ (x i).1)=Measure.pi (fun i ↦ bernoulliMeasure (1:ℕ) 0 (p i)) ∧
      γ.map (fun x i ↦ (x i).2)=Measure.pi (fun i ↦ poissonMeasure (unitInterval.toNNReal (p i))) ∧
      (∫ x, ∑ i, |((x i).1:ℝ)-((x i).2:ℝ)| ∂γ)≤∑ i, (p i:ℝ)^2 := by
  choose C h₁ h₂ hInt hCost using fun i ↦ exists_crossoverBernoulliPoisson_countCoupling (p i)
  let γ := Measure.pi C
  have hFst : Measurable (Prod.fst : ℕ×ℕ → ℕ) := measurable_of_countable _
  have hSnd : Measurable (Prod.snd : ℕ×ℕ → ℕ) := measurable_of_countable _
  let _ (i : J) : IsProbabilityMeasure (C i) :=
    (Measure.isProbabilityMeasure_map_iff hFst.aemeasurable).mp
      (by rw [h₁ i]; infer_instance)
  have hM₁ (i : J) : SigmaFinite ((C i).map Prod.fst) := by rw [h₁ i]; infer_instance
  have hM₂ (i : J) : SigmaFinite ((C i).map Prod.snd) := by rw [h₂ i]; infer_instance
  let _ := hM₁
  let _ := hM₂
  refine ⟨γ,?_,?_,?_⟩
  · rw [Measure.pi_map_pi (fun _ ↦ hFst.aemeasurable)]
    congr 1
    exact funext h₁
  · rw [Measure.pi_map_pi (fun _ ↦ hSnd.aemeasurable)]
    congr 1
    exact funext h₂
  let d (v : ℕ×ℕ) := |(v.1:ℝ)-(v.2:ℝ)|
  have hI (i : J) : Integrable (fun x ↦ d (x i)) γ := integrable_comp_eval (hInt i)
  change (∫ x, ∑ i, d (x i) ∂γ)≤_
  rw [integral_finsetSum _ (fun i _ ↦ hI i)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_comp_eval (hInt i).aestronglyMeasurable]
  exact hCost i

end NHBandPoisson
