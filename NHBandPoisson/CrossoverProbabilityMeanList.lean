module

public import NHBandPoisson.CrossoverProbabilityMeanConvergence

/-! Mean norm limits on changing probability spaces are stable under
finite sums and deterministic coefficients that converge. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)]

theorem tendsto_integral_norm_sub_complex_mul
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (X : ∀ n, Ω n→ℂ) (c : ℂ) (hI : ∀ᶠ n in atTop, Integrable (X n) (μ n))
    (hX : Tendsto (fun n ↦ ∫ x, ‖X n x-c‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖a n*X n x-a₀*c‖ ∂μ n) atTop (𝓝 0) := by
  have h := (ha.norm.mul hX).add (((ha.sub_const a₀).norm).mul_const ‖c‖)
  simp only [mul_zero,sub_self,norm_zero,zero_mul,add_zero] at h
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [hI] with n hn
  have hF : Integrable (fun x ↦ ‖X n x-c‖) (μ n) := (hn.sub (integrable_const c)).norm
  let F (x : Ω n) := ‖a n‖*‖X n x-c‖+‖a n-a₀‖*‖c‖
  have hU : Integrable F (μ n) := (hF.const_mul _).add (integrable_const _)
  have hY : Integrable (fun x ↦ ‖a n*X n x-a₀*c‖) (μ n) := ((hn.const_mul _).sub (integrable_const _)).norm
  refine (integral_mono hY hU (fun x ↦ ?_)).trans_eq ?_
  · rw [show a n*X n x-a₀*c=a n*(X n x-c)+(a n-a₀)*c by ring]
    simpa only [F,norm_mul] using norm_add_le (a n*(X n x-c)) ((a n-a₀)*c)
  · unfold F
    rw [integral_add (hF.const_mul _) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]

theorem integrable_list_sum_complex {α A : Type*} [MeasurableSpace A]
    (μ : Measure A) (s : List α) (X : α→A→ℂ) (hI : ∀ i∈s, Integrable (X i) μ) :
    Integrable (fun x ↦ (s.map fun i ↦ X i x).sum) μ := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simpa only [List.map_cons,List.sum_cons,Pi.add_def] using
      (hI a List.mem_cons_self).add (ih fun i hi ↦ hI i (List.mem_cons_of_mem _ hi))

theorem tendsto_integral_norm_sub_list_sum_complex {α : Type*}
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (s : List α)
    (X : α→∀ n, Ω n→ℂ) (c : α→ℂ)
    (hI : ∀ i∈s, ∀ᶠ n in atTop, Integrable (X i n) (μ n))
    (hX : ∀ i∈s, Tendsto (fun n ↦ ∫ x, ‖X i n x-c i‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖(s.map fun i ↦ X i n x).sum-(s.map c).sum‖ ∂μ n) atTop (𝓝 0) := by
  classical
  induction s with
  | nil => simp
  | cons a s ih =>
    have hTailI (i : α) (hi : i∈s) := hI i (List.mem_cons_of_mem _ hi)
    have hTail := ih hTailI (fun i hi ↦ hX i (List.mem_cons_of_mem _ hi))
    let Y (n : ℕ) (x : Ω n) := (s.map fun i ↦ X i n x).sum
    let d := (s.map c).sum
    have hTailI' : ∀ᶠ n in atTop, Integrable (Y n) (μ n) := by
      have h := (Filter.eventually_all_finset (I:=s.toFinset)).mpr
        (fun i hi ↦ hTailI i (List.mem_toFinset.mp hi))
      exact h.mono fun n hn ↦ integrable_list_sum_complex (μ n) s (fun i ↦ X i n)
        (fun i hi ↦ hn i (List.mem_toFinset.mpr hi))
    have h := (hX a List.mem_cons_self).add hTail
    simp only [add_zero] at h
    refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [hI a List.mem_cons_self,hTailI'] with n ha hn
    have h₁ := (ha.sub (integrable_const (c a))).norm
    have h₂ := (hn.sub (integrable_const d)).norm
    change (∫ x, ‖(X a n x+Y n x)-(c a+d)‖ ∂μ n)≤_
    refine (integral_mono ((ha.add hn).sub (integrable_const _)).norm (h₁.add h₂) (fun x ↦ ?_)).trans_eq ?_
    · change ‖(X a n x+Y n x)-(c a+d)‖≤ ‖X a n x-c a‖+‖Y n x-d‖
      rw [show (X a n x+Y n x)-(c a+d)=(X a n x-c a)+(Y n x-d) by abel]
      exact norm_add_le _ _
    · change (∫ x, ‖X a n x-c a‖+‖Y n x-d‖ ∂μ n)=_
      exact integral_add h₁ h₂

end NHBandPoisson
