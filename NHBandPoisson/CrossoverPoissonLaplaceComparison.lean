module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
public import NHBandPoisson.FinitePlanarPoissonLaw

/-! The independent-arc Laplace comparison. The one-arc deficit
is bounded by a two-point count moment. The product comparison
adds the squared one-hit weights and the intensity deficits. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

theorem crossoverLaplace_singleArc_deficit {n : ℕ} (u : Fin n → ℝ)
    (hu : ∀ i, 0≤u i ∧ u i≤1) :
    0≤(∑ i, u i)-(1-∏ i, (1-u i)) ∧
      (∑ i, u i)-(1-∏ i, (1-u i))≤(n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let v (i : Fin n) := u i.succ
    obtain ⟨h₀,h₁⟩ := ih v (fun i ↦ hu i.succ)
    let Q := ∏ i : Fin n, (1-v i)
    have hP₁ : Q≤1 := by
      calc
        _ ≤ ∏ _ : Fin n, (1:ℝ) := Finset.prod_le_prod₀
          (fun i _ ↦ sub_nonneg.mpr (hu i.succ).2) (fun i _ ↦ sub_le_self _ (hu i.succ).1)
        _ = _ := by simp
    have hS : 1-Q≤(n:ℝ) := by
      have hT : (∑ i, v i)≤(n:ℝ) := by
        calc
          _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ ↦ (hu i.succ).2)
          _ = _ := by simp
      linarith only [hT,h₀]
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    change 0≤u 0+(∑ i, v i)-(1-(1-u 0)*Q) ∧
      u 0+(∑ i, v i)-(1-(1-u 0)*Q)≤((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1)/2
    have hEq : u 0+(∑ i, v i)-(1-(1-u 0)*Q)=((∑ i, v i)-(1-Q))+u 0*(1-Q) := by ring
    rw [hEq]
    refine ⟨add_nonneg h₀ (mul_nonneg (hu 0).1 (sub_nonneg.mpr hP₁)),?_⟩
    have hm : u 0*(1-Q)≤(n:ℝ) :=
      (mul_le_mul (hu 0).2 hS (sub_nonneg.mpr hP₁) zero_le_one).trans_eq (one_mul _)
    push_cast
    nlinarith only [h₁,hm]

private theorem abs_prod_sub_prod_le_sum_abs {J : Type*} (s : Finset J) (p q : J → ℝ)
    (hp : ∀ i∈s, 0≤p i ∧ p i≤1) (hq : ∀ i∈s, 0≤q i ∧ q i≤1) :
    |(∏ i∈s, p i)-(∏ i∈s, q i)|≤∑ i∈s, |p i-q i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hpi := hp i (Finset.mem_insert_self _ _)
    have hqi := hq i (Finset.mem_insert_self _ _)
    have hp' j hj := hp j (Finset.mem_insert_of_mem hj)
    have hq' j hj := hq j (Finset.mem_insert_of_mem hj)
    let P := ∏ j∈s, p j
    let Q := ∏ j∈s, q j
    have hP₀ : 0≤P := Finset.prod_nonneg (fun j hj ↦ (hp' j hj).1)
    have hP₁ : P≤1 := by
      calc
        _ ≤ ∏ _ ∈ s, (1:ℝ) := Finset.prod_le_prod₀ (fun j hj ↦ (hp' j hj).1) (fun j hj ↦ (hp' j hj).2)
        _ = _ := by simp
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    change |p i*P-q i*Q|≤_
    rw [show p i*P-q i*Q=(p i-q i)*P+q i*(P-Q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hP₀,abs_of_nonneg hqi.1]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left hP₁ (abs_nonneg _)).trans_eq (mul_one _))
      ((mul_le_mul hqi.2 (ih hp' hq') (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem exp_neg_sub_one_add_le_sq {a : ℝ} (ha : 0≤a) :
    Real.exp (-a)-(1-a)≤a^2 := by
  have hp : 0<1+a := by linarith
  have h := inv_anti₀ hp (Real.add_one_le_exp a |>.trans_eq' (add_comm _ _))
  rw [← Real.exp_neg] at h
  refine (sub_le_sub_right h (1-a)).trans ?_
  apply sub_le_iff_le_add.mpr
  rw [← one_div]
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_nonneg ha (sq_nonneg a)]

theorem crossoverPoissonLaplace_product_error {J : Type*} [Fintype J] (a b : J → ℝ)
    (ha : ∀ j, 0≤a j ∧ a j≤1) (hab : ∀ j, a j≤b j) :
    |(∏ j, (1-a j))-Real.exp (-(∑ j, b j))|≤∑ j, ((a j)^2+(b j-a j)) := by
  have hb₀ (j : J) : 0≤b j := (ha j).1.trans (hab j)
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  refine (abs_prod_sub_prod_le_sum_abs Finset.univ (fun j ↦ 1-a j) (fun j ↦ Real.exp (-b j))
    (fun j _ ↦ ⟨sub_nonneg.mpr (ha j).2,sub_le_self _ (ha j).1⟩)
    (fun j _ ↦ ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb₀ j))⟩)).trans ?_
  apply Finset.sum_le_sum
  intro j _
  have h₁ : 1-a j≤Real.exp (-a j) := by
    linarith only [Real.add_one_le_exp (-a j)]
  have h₂ : Real.exp (-b j)≤Real.exp (-a j) := Real.exp_le_exp.mpr (neg_le_neg (hab j))
  have hExp : Real.exp (-a j)-Real.exp (-b j)≤b j-a j := by
    rw [show -b j=(-a j)+(-(b j-a j)) by ring,Real.exp_add,← mul_one_sub]
    have hK : 0≤1-Real.exp (-(b j-a j)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (hab j))))
    have hQ : 1-Real.exp (-(b j-a j))≤b j-a j := by
      linarith only [Real.add_one_le_exp (-(b j-a j))]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha j).1)) hQ hK zero_le_one).trans_eq
      (one_mul _)
  rw [show 1-a j-Real.exp (-b j)=(1-a j-Real.exp (-a j))+
    (Real.exp (-a j)-Real.exp (-b j)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),neg_sub,abs_of_nonneg (sub_nonneg.mpr h₂)]
  exact add_le_add (exp_neg_sub_one_add_le_sq (ha j).1) hExp

def crossoverArcLaplaceFirstWeight (f : ℂ → ℝ) (p : FinitePlanarPoisson.State) : ℝ :=
  ∑ i ∈ Finset.range p.1, (1-Real.exp (-f (p.2 i)))

private theorem crossoverArcLaplaceFirstWeight_bounds (f : ℂ → ℝ) (hf : ∀ z, 0≤f z)
    (p : FinitePlanarPoisson.State) :
    0≤crossoverArcLaplaceFirstWeight f p ∧ crossoverArcLaplaceFirstWeight f p≤(p.1:ℝ) := by
  unfold crossoverArcLaplaceFirstWeight
  refine ⟨Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf _))),?_⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range p.1, (1:ℝ) :=
      Finset.sum_le_sum fun i _ ↦ sub_le_self _ (Real.exp_nonneg _)
    _ = _ := by simp

theorem crossoverArcLaplace_pointwise_deficit (f : ℂ → ℝ) (hf : ∀ z, 0≤f z)
    (p : FinitePlanarPoisson.State) :
    let d := crossoverArcLaplaceFirstWeight f p-(1-FinitePlanarPoisson.stateLaplace f p)
    0≤d ∧ d≤(p.1:ℝ)*((p.1:ℝ)-1)/2 := by
  intro d
  let u (i : Fin p.1) := 1-Real.exp (-f (p.2 i))
  have hU (i : Fin p.1) : 0≤u i ∧ u i≤1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf _))),
      sub_le_self _ (Real.exp_nonneg _)⟩
  have hS : (∑ i, u i)=crossoverArcLaplaceFirstWeight f p :=
    Fin.sum_univ_eq_sum_range (fun i ↦ 1-Real.exp (-f (p.2 i))) p.1
  have hP : (∏ i, (1-u i))=FinitePlanarPoisson.stateLaplace f p := by
    simp only [u,sub_sub_cancel]
    rw [FinitePlanarPoisson.stateLaplace,← Finset.sum_neg_distrib,Real.exp_sum]
    exact Fin.prod_univ_eq_prod_range (fun i ↦ Real.exp (-f (p.2 i))) p.1
  simpa only [d,hS,hP] using crossoverLaplace_singleArc_deficit u hU

set_option maxHeartbeats 2500000 in
theorem crossoverArcLaplace_mean_deficit (f : ℂ → ℝ) (hf : Measurable f) (hf₀ : ∀ z, 0≤f z)
    (μ : Measure FinitePlanarPoisson.State) [IsProbabilityMeasure μ]
    (hCount : Integrable (fun p : FinitePlanarPoisson.State ↦ (p.1:ℝ)) μ)
    (hPair : Integrable (fun p : FinitePlanarPoisson.State ↦ (p.1:ℝ)*((p.1:ℝ)-1)/2) μ) :
    let a := 1-∫ p, FinitePlanarPoisson.stateLaplace f p ∂μ
    let b := ∫ p, crossoverArcLaplaceFirstWeight f p ∂μ
    0≤a ∧ a≤1 ∧ a≤b ∧ b-a≤∫ p : FinitePlanarPoisson.State, (p.1:ℝ)*((p.1:ℝ)-1)/2 ∂μ := by
  intro a b
  let G := FinitePlanarPoisson.stateLaplace f
  let H := crossoverArcLaplaceFirstWeight f
  have hG (p : FinitePlanarPoisson.State) : 0≤G p ∧ G p≤1 :=
    ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ ↦ hf₀ _)))⟩
  have hGi : Integrable G μ := Integrable.of_bound
    (FinitePlanarPoisson.measurable_stateLaplace hf).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hG p).1]; exact (hG p).2)
  have hHm : Measurable H := by
    apply measurable_from_prod_countable_right
    intro n
    exact (Finset.range n).measurable_fun_sum (fun i _ ↦
      (Real.measurable_exp.comp (hf.comp (measurable_pi_apply i)).neg).const_sub 1)
  have hHi : Integrable H μ := hCount.mono' hHm.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      obtain ⟨h₀,h₁⟩ := crossoverArcLaplaceFirstWeight_bounds f hf₀ p
      rw [Real.norm_of_nonneg h₀]
      exact h₁)
  have hG1 := integral_mono hGi (integrable_const (1:ℝ)) (fun p ↦ (hG p).2)
  have hA₀ : 0≤a := sub_nonneg.mpr (by simpa only [integral_const,probReal_univ,one_smul,G] using hG1)
  have hA₁ : a≤1 := sub_le_self _ (integral_nonneg (fun p ↦ (hG p).1))
  let T (p : FinitePlanarPoisson.State) := 1-G p
  let g (p : FinitePlanarPoisson.State) := H p-T p
  have hT : Integrable T μ := (integrable_const (1:ℝ)).sub hGi
  have hg : Integrable g μ := hHi.sub hT
  have hDiff : (∫ p, g p ∂μ)=b-a := by
    change (∫ p, H p-T p ∂μ)=b-a
    rw [integral_sub hHi hT]
    have hA : (∫ p, T p ∂μ)=a := by
      unfold T a
      rw [integral_sub (integrable_const _) hGi,integral_const,probReal_univ,one_smul]
    rw [hA]
  have hLower : 0≤b-a := by
    rw [← hDiff]
    exact integral_nonneg (fun p ↦ (crossoverArcLaplace_pointwise_deficit f hf₀ p).1)
  refine ⟨hA₀,hA₁,sub_nonneg.mp hLower,?_⟩
  rw [← hDiff]
  exact integral_mono hg hPair (fun p ↦ (crossoverArcLaplace_pointwise_deficit f hf₀ p).2)

set_option maxHeartbeats 3100000 in
theorem crossoverPoissonLaplace_independentArcs_error {J : Type*} [Fintype J]
    (f : ℂ → ℝ) (hf : Measurable f) (hf₀ : ∀ z, 0≤f z)
    (μ : J → Measure FinitePlanarPoisson.State) [∀ j, IsProbabilityMeasure (μ j)]
    (hCount : ∀ j, Integrable (fun p : FinitePlanarPoisson.State ↦ (p.1:ℝ)) (μ j))
    (hPair : ∀ j, Integrable (fun p : FinitePlanarPoisson.State ↦ (p.1:ℝ)*((p.1:ℝ)-1)/2) (μ j)) :
    let b j := ∫ p, crossoverArcLaplaceFirstWeight f p ∂μ j
    |(∫ p : J → FinitePlanarPoisson.State, (∏ j, FinitePlanarPoisson.stateLaplace f (p j)) ∂Measure.pi μ)-
      Real.exp (-(∑ j, b j))|≤
      ∑ j, ((b j)^2+∫ p : FinitePlanarPoisson.State, (p.1:ℝ)*((p.1:ℝ)-1)/2 ∂μ j) := by
  intro b
  let a j := 1-∫ p, FinitePlanarPoisson.stateLaplace f p ∂μ j
  have hArc (j : J) := crossoverArcLaplace_mean_deficit f hf hf₀ (μ j) (hCount j) (hPair j)
  rw [integral_fintype_prod_eq_prod (fun _ ↦ FinitePlanarPoisson.stateLaplace f)]
  have hEq (j : J) : (∫ p, FinitePlanarPoisson.stateLaplace f p ∂μ j)=1-a j := by
    unfold a
    rw [sub_sub_cancel]
  simp_rw [hEq]
  refine (crossoverPoissonLaplace_product_error a b (fun j ↦ ⟨(hArc j).1,(hArc j).2.1⟩)
    (fun j ↦ (hArc j).2.2.1)).trans ?_
  exact Finset.sum_le_sum (fun j _ ↦ add_le_add
    (pow_le_pow_left₀ (hArc j).1 (hArc j).2.2.1 2) (hArc j).2.2.2)

end NHBandPoisson
