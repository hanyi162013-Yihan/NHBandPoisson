module

public import NHBandPoisson.CrossoverRankOneQuadraticReferenceTrace
public import NHBandPoisson.CrossoverReferenceIntegralConvergence

/-! The quadratic rank-one trace-log converges in mean absolute value
under the independent pinned Gaussian reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Fin.IntCast Fin.NatCast Fin.CommRing ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 2500000 in
theorem exists_tendsto_integral_norm_crossoverRankOneRegularQuadraticTrace_sub
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (‖a n‖^2) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    ∃ z : ℂ, Tendsto (fun n ↦ ∫ x, ‖crossoverRankOneRegularQuadraticTrace (a n)
      (crossoverRankOneReferenceIncrement (w n) (W n) true x)
      (crossoverRankOneReferenceIncrement (w n) (W n) false x)-z‖
        ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro L w ν
  let q (n : ℕ) := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hq₀ : q₀≤1-δ := by dsimp [q₀]; linarith only [hA]
  have hQ : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ := hBulk.mono fun n hn ↦
    ⟨sq_nonneg _,by dsimp [q]; linarith only [hn]⟩
  let Ω (n : ℕ) := (Fin (L n) → ℝ)×(Fin (L n) → ℝ)
  let μ (n : ℕ) : Measure (Ω n) := Measure.prod (ν n) (ν n)
  let I₁ := Fin 9 × (Fin 2 → Fin 5)
  let I₂ := Fin 9 × Fin 9 × Fin 5 × Fin 5
  let k (r s : Fin 5) := crossoverRankOneIncrementOffset s-crossoverRankOneIncrementOffset r
  let t := crossoverRankOneIncrementField
  let C (u : I₁) (n : ℕ) := crossoverRankOneRegularSingleTraceWeight (l n) (a n) u.1 u.2
  let D (u : I₂) (n : ℕ) :=
    crossoverRankOneRegularDoubleTraceWeight (l n) (a n) u.1 u.2.1 u.2.2.1 u.2.2.2
  let C₀ (u : I₁) (j : ℤ) := if j=0 then crossoverRankOneInfiniteSingleTraceCoefficient a₀ u.1*
    crossoverRankOneLocalQuadraticMonomial a₀ u.2 u.1 else 0
  let D₀ (u : I₂) (j : ℤ) := crossoverRankOneInfiniteRegularTraceLagCoefficient a₀ u.1 u.2.1 j*
    crossoverRankOneLocalLinearMonomial a₀ u.2.2.1 u.1*
    crossoverRankOneLocalLinearMonomial a₀ u.2.2.2 u.2.1
  let f₁ (u : I₁) (n : ℕ) (x : Ω n) :=
    crossoverWeightedPairLagSum (w n) (W n) (C u n) (k (u.2 0) (u.2 1)) (t (u.2 0)) (t (u.2 1)) x
  let f₂ (u : I₂) (n : ℕ) (x : Ω n) :=
    crossoverWeightedPairLagSum (w n) (W n) (D u n) (k u.2.2.1 u.2.2.2) (t u.2.2.1) (t u.2.2.2) x
  let g₁ (u : I₁) := ∑' j : ℤ, C₀ u j*
    (crossoverScalarPairLagAverageLimit q₀ τ (j+k (u.2 0) (u.2 1)) (t (u.2 0)) (t (u.2 1)):ℂ)
  let g₂ (u : I₂) := ∑' j : ℤ, D₀ u j*
    (crossoverScalarPairLagAverageLimit q₀ τ (j+k u.2.2.1 u.2.2.2) (t u.2.2.1) (t u.2.2.2):ℂ)
  have h₁ (u : I₁) : Tendsto (fun n ↦ ∫ x, ‖f₁ u n x-g₁ u‖ ∂μ n) atTop (𝓝 0) := by
    let P (n) := crossoverRankOneRegularSingleTraceCoefficient (l n) (a n) u.1*
      crossoverRankOneLocalQuadraticMonomial (a n) u.2 u.1
    let P₀ := crossoverRankOneInfiniteSingleTraceCoefficient a₀ u.1*
      crossoverRankOneLocalQuadraticMonomial a₀ u.2 u.1
    have hP : Tendsto P atTop (𝓝 P₀) :=
      (tendsto_crossoverRankOneRegularSingleTraceCoefficient hδ hδ₁ a a₀ ha hA hBulk l hl u.1).mul
      ((continuous_crossoverRankOneLocalQuadraticMonomial u.2 u.1).continuousAt.tendsto.comp ha)
    let R := ‖P₀‖+1
    have hR : 0≤R := by unfold R; positivity
    have hBound : ∀ᶠ n in atTop, ∀ j, ‖C u n j‖≤R*(1/2:ℝ)^(cyclicBlockDistance j 0) := by
      filter_upwards [hP.norm.eventually_lt_const (show ‖P₀‖<R by unfold R; linarith)] with n hn j
      by_cases hj : j=0
      · subst j
        simpa only [C,crossoverRankOneRegularSingleTraceWeight,ite_true,P,cyclicBlockDistance_self,pow_zero,mul_one]
          using hn.le
      · simp only [C,crossoverRankOneRegularSingleTraceWeight,hj,ite_false,norm_zero]
        positivity
    have hLim (j : ℤ) : Tendsto (fun n ↦ C u n (Int.cast j)) atTop (𝓝 (C₀ u j)) := by
      by_cases hj : j=0
      · subst j
        simpa only [C,C₀,crossoverRankOneRegularSingleTraceWeight,Int.cast_zero,ite_true,P,P₀] using hP
      · rw [show C₀ u j=0 by simp [C₀,hj]]
        refine (tendsto_const_nhds (x:=(0:ℂ))).congr' ?_
        filter_upwards [eventually_fin_intCast_eq_zero_iff l hl j] with n hn
        have h : (Int.cast j:Fin (L n))≠0 := fun h ↦ hj (hn.mp h)
        simp [C,crossoverRankOneRegularSingleTraceWeight,h]
    exact tendsto_integral_norm_crossoverWeightedPairLagSum_sub hδ hδ₁ (sq_nonneg _) hq₀ q W hq hQ
      l hl hW hAspect (C u) (C₀ u) hR (by norm_num) (by norm_num) hBound hLim
      (k (u.2 0) (u.2 1)) (t (u.2 0)) (t (u.2 1))
  obtain ⟨K,r,hK,hr₀,hr₁,hDecay⟩ := exists_crossoverRankOneRegularTraceLagCoefficient_geometric hδ
  have h₂ (u : I₂) : Tendsto (fun n ↦ ∫ x, ‖f₂ u n x-g₂ u‖ ∂μ n) atTop (𝓝 0) := by
    let A (n) := crossoverRankOneLocalLinearMonomial (a n) u.2.2.1 u.1
    let B (n) := crossoverRankOneLocalLinearMonomial (a n) u.2.2.2 u.2.1
    let A₀ := crossoverRankOneLocalLinearMonomial a₀ u.2.2.1 u.1
    let B₀ := crossoverRankOneLocalLinearMonomial a₀ u.2.2.2 u.2.1
    have hLinA : Tendsto A atTop (𝓝 A₀) :=
      (continuous_crossoverRankOneLocalLinearMonomial _ _).continuousAt.tendsto.comp ha
    have hLinB : Tendsto B atTop (𝓝 B₀) :=
      (continuous_crossoverRankOneLocalLinearMonomial _ _).continuousAt.tendsto.comp ha
    let R := K*(‖A₀‖+1)*(‖B₀‖+1)
    have hR : 0≤R := by unfold R; positivity
    have hBound : ∀ᶠ n in atTop, ∀ j, ‖D u n j‖≤R*r^(cyclicBlockDistance j 0) := by
      filter_upwards [hBulk,(tendsto_atTop.1 hl) 2,
        hLinA.norm.eventually_lt_const (show ‖A₀‖<‖A₀‖+1 by linarith),
        hLinB.norm.eventually_lt_const (show ‖B₀‖<‖B₀‖+1 by linarith)] with n hn hL hA' hB' j
      have hD := hDecay (l n) (by omega) (a n) hn u.1 u.2.1 j
      change ‖crossoverRankOneRegularTraceLagCoefficient (l n) (a n) u.1 u.2.1 j*A n*B n‖≤_
      simp only [norm_mul]
      exact (mul_le_mul (mul_le_mul hD hA'.le (norm_nonneg _) (by positivity)) hB'.le
        (norm_nonneg _) (by positivity)).trans_eq (by unfold R; ring)
    have hLim (j : ℤ) : Tendsto (fun n ↦ D u n (Int.cast j)) atTop (𝓝 (D₀ u j)) :=
      ((tendsto_crossoverRankOneRegularTraceLagCoefficient hδ hδ₁ a a₀ ha hA hBulk l hl u.1 u.2.1 j).mul hLinA).mul hLinB
    exact tendsto_integral_norm_crossoverWeightedPairLagSum_sub hδ hδ₁ (sq_nonneg _) hq₀ q W hq hQ
      l hl hW hAspect (D u) (D₀ u) hR hr₀.le hr₁ hBound hLim
      (k u.2.2.1 u.2.2.2) (t u.2.2.1) (t u.2.2.2)
  let f : I₁⊕I₂ → (n : ℕ) → Ω n → ℂ := Sum.elim f₁ (fun u n x ↦ -(f₂ u n x/2))
  let g : I₁⊕I₂ → ℂ := Sum.elim g₁ (fun u ↦ -(g₂ u/2))
  have hI : ∀ u : I₁⊕I₂, ∀ n, Integrable (f u n) (μ n) := by
    rintro (u|u) n
    · exact integrable_crossoverWeightedPairLagSum _ _ _ _ _ _
    · exact ((integrable_crossoverWeightedPairLagSum _ _ _ _ _ _).div_const (2:ℂ)).neg
  have hF (u : I₁⊕I₂) : Tendsto (fun n ↦ ∫ x, ‖f u n x-g u‖ ∂μ n) atTop (𝓝 0) := by
    rcases u with u|u
    · exact h₁ u
    · have h := (h₂ u).div_const (2:ℝ)
      rw [zero_div] at h
      refine h.congr fun n ↦ ?_
      change _=(∫ x, ‖-(f₂ u n x/2)-(-(g₂ u/2))‖ ∂μ n)
      have hD (x : Ω n) : -(f₂ u n x/2)-(-(g₂ u/2))= -((f₂ u n x-g₂ u)/2) := by ring
      simp_rw [hD,norm_neg,norm_div,Complex.norm_ofNat,integral_div]
  let : ∀ n, IsFiniteMeasure (μ n) := fun _ ↦ inferInstance
  refine ⟨∑ u, g u,?_⟩
  have h := tendsto_integral_norm_finsetSum_sub_const Finset.univ μ f g (fun u _ ↦ hI u) (fun u _ ↦ hF u)
  refine h.congr' ?_
  filter_upwards [hBulk,hW.eventually_gt_atTop 0] with n hn hWn
  have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
  apply integral_congr_ae
  filter_upwards with x
  rw [crossoverRankOneRegularQuadraticTrace_reference_eq (a n) hG (w n) hWn.le]
  simp only [I₁,I₂,Fintype.sum_sum_type,Fintype.sum_prod_type,f,f₁,f₂,C,D,k,t,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_neg_distrib,← Finset.sum_div,sub_eq_add_neg]

end NHBandPoisson
