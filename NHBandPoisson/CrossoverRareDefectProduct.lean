module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A product of single-site defect factors can be integrated on the
event that at least one site is defective. The bound retains a
single-site defect integral and a product of the untouched marginals. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

theorem lintegral_pi_product_of_measurable
    {J A : Type*} [Fintype J] [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : J→A→ℝ≥0∞) (hf : ∀ i,Measurable (f i)) :
    (∫⁻ x : J→A, ∏ i,f i (x i) ∂Measure.pi (fun _ : J ↦ μ))=
      ∏ i, ∫⁻ y,f i y ∂μ := by
  let P := Measure.pi (fun _ : J ↦ μ)
  let F (i : J) (x : J→A) := f i (x i)
  have hF (i : J) : Measurable (F i) := (hf i).comp (measurable_pi_apply i)
  have hInd : iIndepFun F P := iIndepFun_pi (fun i ↦ (hf i).aemeasurable)
  change (∫⁻ x, ∏ i,F i x ∂P)=_
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hInd hF]
  exact Finset.prod_congr rfl fun i _ ↦ (measurePreserving_eval (μ:=fun _ : J ↦ μ) i).lintegral_comp (hf i)

set_option maxHeartbeats 1800000 in
theorem setLIntegral_pi_product_rareDefect_le
    {J A : Type*} [Fintype J] [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (D : Set A) (hD : MeasurableSet D) (f : A→ℝ≥0∞) (hf : Measurable f)
    (hRegular : ∀ x∉D,f x=1) {ε : ℝ≥0∞}
    (hRare : (∫⁻ x in D,f x ∂μ)≤ε) :
    (∫⁻ x : J→A in {x | ∃ i,x i∈D}, ∏ i,f (x i) ∂Measure.pi (fun _ : J ↦ μ))≤
      Fintype.card J*ε*(1+ε)^(Fintype.card J-1) := by
  classical
  let P := Measure.pi (fun _ : J ↦ μ)
  let E : Set (J→A) := {x | ∃ i,x i∈D}
  have hE : MeasurableSet E := by
    rw [show E=⋃ i : J,(fun x : J→A ↦ x i) ⁻¹' D by ext x; simp [E]]
    exact MeasurableSet.iUnion fun _ ↦ hD.preimage (measurable_pi_apply _)
  let g := D.indicator f
  have hg : Measurable g := hf.indicator hD
  have hTotal : (∫⁻ y,f y ∂μ)≤1+ε := by
    rw [← lintegral_add_compl f hD]
    have hRest : (∫⁻ y in Dᶜ,f y ∂μ)≤1 := by
      rw [show (∫⁻ y in Dᶜ,f y ∂μ)=(∫⁻ _ in Dᶜ,(1:ℝ≥0∞) ∂μ) from
        setLIntegral_congr_fun hD.compl (fun y hy ↦ hRegular y hy)]
      rw [lintegral_const,one_mul,Measure.restrict_apply_univ]
      exact prob_le_one
    exact (add_le_add hRare hRest).trans_eq (add_comm _ _)
  let w (i j : J) (y : A) := if j=i then g y else f y
  have hw (i j : J) : Measurable (w i j) := by
    unfold w
    split_ifs <;> assumption
  let F (x : J→A) := ∏ i,f (x i)
  have hPoint (x : J→A) : E.indicator F x≤∑ i, ∏ j,w i j (x j) := by
    by_cases hx : x∈E
    · rw [Set.indicator_of_mem hx]
      obtain ⟨i,hi⟩ := hx
      have hEq : (∏ j,w i j (x j))=F x := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hji : j=i
        · subst j
          simp only [w,ite_eq_left rfl,g,Set.indicator_of_mem hi]
        · simp only [w,ite_eq_right hji]
      rw [← hEq]
      exact Finset.single_le_sum (f:=fun t : J ↦ ∏ j,w t j (x j)) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    · simp only [Set.indicator_of_notMem hx,zero_le]
  have hI (i : J) : (∫⁻ x,∏ j,w i j (x j) ∂P)≤ε*(1+ε)^(Fintype.card J-1) := by
    rw [lintegral_pi_product_of_measurable μ (w i) (hw i),
      ← Finset.insert_erase (Finset.mem_univ i),Finset.prod_insert (Finset.notMem_erase i _)]
    have hi : (∫⁻ y,w i i y ∂μ)≤ε := by
      simpa only [w,ite_eq_left rfl,g,lintegral_indicator hD] using hRare
    refine mul_le_mul' hi ?_
    calc
      _ ≤ ∏ _ ∈ Finset.univ.erase i,(1+ε) := by
        apply Finset.prod_le_prod
        intro j hj
        simpa only [w,ite_eq_right (Finset.ne_of_mem_erase hj)] using hTotal
      _ = _ := by
        rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
  rw [← lintegral_indicator hE]
  refine (lintegral_mono hPoint).trans ?_
  let u (i : J) (x : J→A) := ∏ j,w i j (x j)
  have hu (i : J) : Measurable (u i) :=
    Finset.measurable_fun_prod _ fun j _ ↦ (hw i j).comp (measurable_pi_apply j)
  change (∫⁻ x,∑ i,u i x ∂P)≤_
  rw [lintegral_finsetSum Finset.univ (f:=u) (fun i _ ↦ hu i)]
  calc
    _ ≤ ∑ _ : J,ε*(1+ε)^(Fintype.card J-1) := Finset.sum_le_sum fun i _ ↦ hI i
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem tendsto_setLIntegral_pi_product_rareDefect_zero
    {A : Type*} [MeasurableSpace A] (J : ℕ→Type*) [∀ n,Fintype (J n)]
    (μ : ℕ→Measure A) [∀ n,IsProbabilityMeasure (μ n)]
    (D : Set A) (hD : MeasurableSet D) (f : ℕ→A→ℝ≥0∞) (hf : ∀ n,Measurable (f n))
    (hRegular : ∀ n x,x∉D → f n x=1) (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n)
    (hRare : ∀ᶠ n in atTop,(∫⁻ x in D,f n x ∂μ n)≤ENNReal.ofReal (ε n))
    (hRate : Tendsto (fun n ↦ (Fintype.card (J n):ℝ)*ε n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x : J n→A in {x | ∃ i,x i∈D}, ∏ i,f n (x i) ∂Measure.pi (fun _ : J n ↦ μ n))
      atTop (𝓝 0) := by
  let p (n : ℕ) := (Fintype.card (J n):ℝ)*ε n
  have hUpper : ∀ᶠ n in atTop,
      (∫⁻ x : J n→A in {x | ∃ i,x i∈D}, ∏ i,f n (x i) ∂Measure.pi (fun _ : J n ↦ μ n))≤
      ENNReal.ofReal (p n*Real.exp (p n)) := by
    filter_upwards [hRare] with n hn
    refine (setLIntegral_pi_product_rareDefect_le (J:=J n) (μ n) D hD (f n) (hf n) (hRegular n) hn).trans ?_
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (hε n),
      ← ENNReal.ofReal_pow (add_nonneg zero_le_one (hε n)),← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (hε n))]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (hε n))
    calc
      _ ≤ (Real.exp (ε n))^(Fintype.card (J n)-1) :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (hε n))
          (by simpa only [add_comm] using Real.add_one_le_exp (ε n)) _
      _ = Real.exp (((Fintype.card (J n)-1:ℕ):ℝ)*ε n) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (p n) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card (J n)) 1) (hε n))
  have hLim : Tendsto (fun n ↦ ENNReal.ofReal (p n*Real.exp (p n))) atTop (𝓝 0) := by
    have h := hRate.mul (Real.continuous_exp.continuousAt (x:=0).tendsto.comp hRate)
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    change Tendsto (fun n ↦ ENNReal.ofReal (p n * Real.exp (p n))) atTop
      (𝓝 (ENNReal.ofReal (0 * Real.exp 0))) at hc
    simpa only [zero_mul, ENNReal.ofReal_zero] using hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Filter.Eventually.of_forall fun _ ↦ zero_le) hUpper

end NHBandPoisson
