module

public import NHBandPoisson.CrossoverBulkQuadraticTraceLag
public import NHBandPoisson.CrossoverRankOneQuadraticReferenceTrace
public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay
public import NHBandPoisson.CrossoverCyclicLagMeanTransfer
public import NHBandPoisson.CrossoverReferenceIntegralConvergence

/-! Fixed-lag mean limits determine the entire quadratic trace-log
for the nine local stencil terms, uniformly inside the bulk. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology BigOperators Fin.IntCast Fin.CommRing

namespace NHBandPoisson

variable {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]

theorem tendsto_integral_norm_const_mul_sub_of_eventually_integrable
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (f : ∀ n,Ω n→ℂ) (c : ℕ→ℂ) (f₀ c₀ : ℂ)
    (hI : ∀ᶠ n in atTop,Integrable (f n) (μ n)) (hc : Tendsto c atTop (𝓝 c₀))
    (hf : Tendsto (fun n ↦ ∫ x,‖f n x-f₀‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖c n*f n x-c₀*f₀‖ ∂μ n) atTop (𝓝 0) := by
  have h := (hc.norm.mul hf).add ((hc.sub_const c₀).norm.mul_const ‖f₀‖)
  simp only [mul_zero,sub_self,norm_zero,zero_mul,add_zero] at h
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [hI] with n hn
  have h₁ : Integrable (fun x ↦ ‖c n‖*‖f n x-f₀‖) (μ n) :=
    (hn.sub (integrable_const f₀)).norm.const_mul ‖c n‖
  have h₂ : Integrable (fun _ : Ω n ↦ ‖c n-c₀‖*‖f₀‖) (μ n) := integrable_const _
  calc
    _ ≤ ∫ x,‖c n‖*‖f n x-f₀‖+‖c n-c₀‖*‖f₀‖ ∂μ n := by
      apply integral_mono ((hn.const_mul (c n)).sub (integrable_const _)).norm (h₁.add h₂)
      intro x
      change ‖c n*f n x-c₀*f₀‖≤‖c n‖*‖f n x-f₀‖+‖c n-c₀‖*‖f₀‖
      rw [show c n*f n x-c₀*f₀=c n*(f n x-f₀)+(c n-c₀)*f₀ by ring]
      simpa only [norm_mul] using norm_add_le (c n*(f n x-f₀)) ((c n-c₀)*f₀)
    _ = _ := by
      rw [integral_add h₁ h₂,integral_const_mul,integral_const,probReal_univ,one_smul]

theorem tendsto_integral_norm_const_mul_sub
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (f : ∀ n,Ω n→ℂ) (c : ℕ→ℂ) (f₀ c₀ : ℂ)
    (hI : ∀ n,Integrable (f n) (μ n)) (hc : Tendsto c atTop (𝓝 c₀))
    (hf : Tendsto (fun n ↦ ∫ x,‖f n x-f₀‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖c n*f n x-c₀*f₀‖ ∂μ n) atTop (𝓝 0) :=
  tendsto_integral_norm_const_mul_sub_of_eventually_integrable μ f c f₀ c₀ (.of_forall hI) hc hf

theorem tendsto_integral_norm_finsetSum_sub_const_of_eventually_integrable {I E : Type*} [NormedAddCommGroup E]
    (S : Finset I) (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (f : I → (n : ℕ) → Ω n → E) (g : I → E)
    (hI : ∀ᶠ n in atTop,∀ i∈S,Integrable (f i n) (μ n))
    (hF : ∀ i∈S, Tendsto (fun n ↦ ∫ x, ‖f i n x-g i‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖(∑ i ∈ S, f i n x)-(∑ i ∈ S, g i)‖ ∂μ n) atTop (𝓝 0) := by
  have h := tendsto_finsetSum S (fun i hi ↦ hF i hi)
  simp only [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  · filter_upwards [hI] with n hn
    have hD (i) (hi : i∈S) : Integrable (fun x ↦ ‖f i n x-g i‖) (μ n) :=
      ((hn i hi).sub (integrable_const _)).norm
    rw [← integral_finsetSum S hD]
    have hU : Integrable (fun x ↦ ∑ i ∈ S, f i n x) (μ n) :=
      integrable_finsetSum S (fun i hi ↦ hn i hi)
    refine integral_mono (hU.sub (integrable_const _)).norm (integrable_finsetSum S hD) fun x ↦ ?_
    simp only [← Finset.sum_sub_distrib]
    exact norm_sum_le _ _

set_option maxHeartbeats 5100000 in
theorem tendsto_integral_norm_crossoverBulkQuadraticTrace_sub_of_eventually_integrable
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (Q : Fin 9→∀ n,Ω n→ℂ) (P : Fin 9→Fin 9→∀ n,Fin (l n+1)→Ω n→ℂ)
    (q : Fin 9→ℂ) (p : Fin 9→Fin 9→ℤ→ℂ)
    (hIQ : ∀ᶠ n in atTop,∀ c,Integrable (Q c n) (μ n))
    (hIP : ∀ᶠ n in atTop,∀ c d j,Integrable (P c d n j) (μ n))
    (hQ : ∀ c,Tendsto (fun n ↦ ∫ x,‖Q c n x-q c‖ ∂μ n) atTop (𝓝 0))
    (hP : ∀ c d (j : ℤ),Tendsto (fun n ↦ ∫ x,‖P c d n (Int.cast j) x-p c d j‖ ∂μ n)
      atTop (𝓝 0))
    {B : ℝ} (hB : 0≤B) (hMean : ∀ᶠ n in atTop,∀ c d j,(∫ x,‖P c d n j x‖ ∂μ n)≤B)
    (hMean₀ : ∀ c d j,‖p c d j‖≤B) :
    let s (n : ℕ) := crossoverRankOneRegularSingleTraceCoefficient (l n) (a n)
    let t (n : ℕ) := crossoverRankOneRegularTraceLagCoefficient (l n) (a n)
    let s₀ := crossoverRankOneInfiniteSingleTraceCoefficient a₀
    let t₀ := crossoverRankOneInfiniteRegularTraceLagCoefficient a₀
    Tendsto (fun n ↦ ∫ x,‖((∑ c,s n c*Q c n x)-(∑ c,∑ d,∑ j,t n c d j*P c d n j x)/2)-
      ((∑ c,s₀ c*q c)-(∑ c,∑ d,∑' j,t₀ c d j*p c d j)/2)‖ ∂μ n) atTop (𝓝 0) := by
  intro s t s₀ t₀
  obtain ⟨C,r,hC,hr,hr₁,hDecay⟩ := exists_crossoverRankOneRegularTraceLagCoefficient_geometric hδ
  have hS (c : Fin 9) : Tendsto (fun n ↦ ∫ x,‖s n c*Q c n x-s₀ c*q c‖ ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_norm_const_mul_sub_of_eventually_integrable μ (Q c) (fun n ↦ s n c)
      (q c) (s₀ c) (hIQ.mono fun _ h ↦ h c)
      (tendsto_crossoverRankOneRegularSingleTraceCoefficient hδ hδ₁ a a₀ ha hA hBulk l hl c) (hQ c)
  have hT (c d : Fin 9) : Tendsto (fun n ↦ ∫ x,‖(∑ j,t n c d j*P c d n j x)-
      (∑' j,t₀ c d j*p c d j)‖ ∂μ n) atTop (𝓝 0) := by
    apply tendsto_integral_norm_crossoverCyclicLagSum_sub μ l hl (fun n ↦ t n c d) (t₀ c d)
      (P c d) (p c d) (hIP.mono fun _ h ↦ h c d) hC.le hr.le hr₁ hB
    · filter_upwards [hBulk,hl.eventually_ge_atTop 2] with n hn hL j
      exact hDecay (l n) (by omega) (a n) hn c d j
    · exact hMean.mono fun n hn ↦ hn c d
    · exact hMean₀ c d
    · exact tendsto_crossoverRankOneRegularTraceLagCoefficient hδ hδ₁ a a₀ ha hA hBulk l hl c d
    · exact hP c d
  let I := Fin 9 ⊕ (Fin 9×Fin 9)
  let f : I→∀ n,Ω n→ℂ := Sum.elim (fun c n x ↦ s n c*Q c n x)
    (fun u n x ↦ -(∑ j,t n u.1 u.2 j*P u.1 u.2 n j x)/2)
  let g : I→ℂ := Sum.elim (fun c ↦ s₀ c*q c) (fun u ↦ -(∑' j,t₀ u.1 u.2 j*p u.1 u.2 j)/2)
  have hI : ∀ᶠ n in atTop,∀ u : I,Integrable (f u n) (μ n) := by
    filter_upwards [hIQ,hIP] with n hQ' hP' u
    rcases u with c|⟨c,d⟩
    · exact (hQ' c).const_mul _
    · exact ((integrable_finsetSum _ fun j _ ↦ (hP' c d j).const_mul _).neg).div_const _
  have hF (u : I) : Tendsto (fun n ↦ ∫ x,‖f u n x-g u‖ ∂μ n) atTop (𝓝 0) := by
    rcases u with c|⟨c,d⟩
    · exact hS c
    · have h := (hT c d).div_const (2:ℝ)
      rw [zero_div] at h
      refine h.congr fun n ↦ ?_
      let U (x : Ω n) := ∑ j,t n c d j*P c d n j x
      let V := ∑' j,t₀ c d j*p c d j
      change (∫ x,‖U x-V‖ ∂μ n)/2=∫ x,‖(-U x)/2-(-V)/2‖ ∂μ n
      have hEq (x : Ω n) : (-U x)/2-(-V)/2= -((U x-V)/2) := by ring
      simp_rw [hEq,norm_neg,norm_div,Complex.norm_ofNat,integral_div]
  have h := tendsto_integral_norm_finsetSum_sub_const_of_eventually_integrable Finset.univ μ f g
    (hI.mono fun _ h u _ ↦ h u) (fun u _ ↦ hF u)
  simpa only [f,g,I,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    ← Finset.sum_div,Finset.sum_neg_distrib,neg_div,sub_eq_add_neg] using h

set_option maxHeartbeats 5100000 in
theorem tendsto_integral_norm_crossoverBulkQuadraticTrace_sub
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (Q : Fin 9→∀ n,Ω n→ℂ) (P : Fin 9→Fin 9→∀ n,Fin (l n+1)→Ω n→ℂ)
    (q : Fin 9→ℂ) (p : Fin 9→Fin 9→ℤ→ℂ)
    (hIQ : ∀ c n,Integrable (Q c n) (μ n))
    (hIP : ∀ c d n j,Integrable (P c d n j) (μ n))
    (hQ : ∀ c,Tendsto (fun n ↦ ∫ x,‖Q c n x-q c‖ ∂μ n) atTop (𝓝 0))
    (hP : ∀ c d (j : ℤ),Tendsto (fun n ↦ ∫ x,‖P c d n (Int.cast j) x-p c d j‖ ∂μ n)
      atTop (𝓝 0))
    {B : ℝ} (hB : 0≤B) (hMean : ∀ᶠ n in atTop,∀ c d j,(∫ x,‖P c d n j x‖ ∂μ n)≤B)
    (hMean₀ : ∀ c d j,‖p c d j‖≤B) :
    let s (n : ℕ) := crossoverRankOneRegularSingleTraceCoefficient (l n) (a n)
    let t (n : ℕ) := crossoverRankOneRegularTraceLagCoefficient (l n) (a n)
    let s₀ := crossoverRankOneInfiniteSingleTraceCoefficient a₀
    let t₀ := crossoverRankOneInfiniteRegularTraceLagCoefficient a₀
    Tendsto (fun n ↦ ∫ x,‖((∑ c,s n c*Q c n x)-(∑ c,∑ d,∑ j,t n c d j*P c d n j x)/2)-
      ((∑ c,s₀ c*q c)-(∑ c,∑ d,∑' j,t₀ c d j*p c d j)/2)‖ ∂μ n) atTop (𝓝 0) :=
  tendsto_integral_norm_crossoverBulkQuadraticTrace_sub_of_eventually_integrable μ hδ hδ₁ a a₀ ha hA hBulk
    l hl Q P q p (.of_forall fun n c ↦ hIQ c n) (.of_forall fun n c d j ↦ hIP c d n j) hQ hP hB hMean hMean₀

end NHBandPoisson
