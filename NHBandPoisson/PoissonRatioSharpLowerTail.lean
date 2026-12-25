module

public import NHBandPoisson.PoissonRatioSharpLowerTailWindow

/-! Matching lower and upper exponential rates for the centered log
mass ratio. The thresholds are uniform over the bulk and over every
compact range of deviation slopes below one. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

/-- Each individual tail already has the same lower exponential rate
as the absolute tail. -/
theorem poisson_ratio_sharp_lower_tail {δ ε A : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) (hA : A < 1) :
    ∃ T > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n,
      let τ := poissonColumnTime i j z
      T ≤ τ → ∀ a ∈ Icc (0:ℝ) A,
      let L := Real.exp (-(a^2/2+ε)*τ)
      L ≤ (openMatrixLaw W n).real {X | a*τ ≤ |openColumnLogRatio i j z X-τ/2|} ∧
      ∀ s : ℝ, s=1 ∨ s= -1 →
        L ≤ (openMatrixLaw W n).real {X | a*τ ≤ s*(openColumnLogRatio i j z X-τ/2)} := by
  obtain ⟨T,hT,h⟩ := poisson_ratio_sharp_lower_window hδ hδ' hε hA zero_lt_one
  refine ⟨T,hT,?_⟩
  filter_upwards [h] with W hW n hn hn' z hz i j
  intro τ ht a ha L
  have hl := hW n hn hn' z hz i j ht a ha
  constructor
  · refine (hl 1 (Or.inl rfl)).trans (measureReal_mono ?_)
    intro X hX
    exact (hX.1.trans_eq (one_mul _)).trans (le_abs_self _)
  · intro s hs
    exact (hl s hs).trans (measureReal_mono fun X hX ↦ hX.1)

private theorem sharpRatio_log_bounds {P C ε τ a : ℝ} (hC : 0<C) (hε : 0<ε) (hτ : 0<τ)
    (ht : Real.log C / (ε/2) < τ) (hl : Real.exp (-(a^2/2+ε/2)*τ) ≤ P)
    (hu : P ≤ C * Real.exp (-(a^2/2-ε/2)*τ)) :
    |Real.log P / τ - -(a^2/2)| < ε := by
  have hp := (Real.exp_pos _).trans_le hl
  have h₁ := Real.log_le_log (Real.exp_pos _) hl
  have h₂ := Real.log_le_log hp hu
  rw [Real.log_exp] at h₁
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h₂
  have h₃ := (div_lt_iff₀ (half_pos hε)).mp ht
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hτ, div_lt_iff₀ hτ]
  constructor <;> linarith only [h₁,h₂,h₃,mul_pos hε hτ]

/-- The normalized logarithms of both one-sided probabilities and the
absolute deviation probability are uniformly within ε of −a²/2. -/
theorem poisson_ratio_sharp_log_tail_threshold {δ ε A : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) (hA : A < 1) :
    ∃ T > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n,
      let τ := poissonColumnTime i j z
      T ≤ τ → ∀ a ∈ Ioc (0:ℝ) A,
      let μ := openMatrixLaw W n
      let S := openColumnLogRatio i j z
      |Real.log (μ.real {X | a*τ ≤ |S X-τ/2|}) / τ - -(a^2/2)| < ε ∧
      ∀ s : ℝ, s=1 ∨ s= -1 →
        |Real.log (μ.real {X | a*τ ≤ s*(S X-τ/2)}) / τ - -(a^2/2)| < ε := by
  obtain ⟨T,hT,hL⟩ := poisson_ratio_sharp_lower_tail hδ hδ' (half_pos hε) hA
  obtain ⟨C,hC,hU⟩ := poisson_ratio_sharp_deviation hδ hδ' (half_pos hε)
  refine ⟨max T (Real.log C / (ε/2) + 1),hT.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hL,hU] with W hL hU n hn hn' z hz i j
  intro τ ht a ha μ S
  have h₁ : T ≤ τ := (le_max_left _ _).trans ht
  have h₂ : Real.log C / (ε/2) < τ := (lt_add_one _).trans_le ((le_max_right _ _).trans ht)
  obtain ⟨habs,hsign⟩ := hL n hn hn' z hz i j h₁ a ⟨ha.1.le,ha.2⟩
  have hu := hU n hn hn' z hz i j a ⟨ha.1,ha.2.trans hA.le⟩
  have ht₀ := hT.trans_le h₁
  refine ⟨sharpRatio_log_bounds hC hε ht₀ h₂ habs hu,?_⟩
  intro s hs
  refine sharpRatio_log_bounds hC hε ht₀ h₂ (hsign s hs) ((measureReal_mono ?_).trans hu)
  intro X hX
  have h : s*(S X-τ/2) ≤ |S X-τ/2| := by
    rcases hs with rfl|rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  exact le_trans hX h

/-- Exact logarithmic tail asymptotics for every fixed slope strictly
between zero and one, along arbitrary admissible moving parameters. -/
theorem poisson_ratio_sharp_log_tail_limit {δ a : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    {α : Type*} {l : Filter α} {W n : α → ℕ} {z : α → ℂ}
    (i : ∀ k, Site (W k) (n k)) (j : ∀ k, Fin (n k))
    (hW : Tendsto W l atTop) (hn : ∀ᶠ k in l, 2 ≤ n k ∧ n k ≤ (W k)^2)
    (hz : ∀ᶠ k in l, z k ∈ bulk δ)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ)/(W k)) l atTop) :
    let τ (k : α) := poissonColumnTime (i k) (j k) (z k)
    let μ (k : α) := openMatrixLaw (W k) (n k)
    let S (k : α) := openColumnLogRatio (i k) (j k) (z k)
    Tendsto (fun k ↦ Real.log ((μ k).real {X | a*τ k ≤ |S k X-τ k/2|}) / τ k)
      l (𝓝 (-(a^2/2))) ∧
    ∀ s : ℝ, s=1 ∨ s= -1 →
      Tendsto (fun k ↦ Real.log ((μ k).real {X | a*τ k ≤ s*(S k X-τ k/2)}) / τ k)
        l (𝓝 (-(a^2/2))) := by
  intro τ μ S
  have ht := tendsto_poissonColumnTime_atTop hδ i j hz hd
  have h (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ k in l,
        |Real.log ((μ k).real {X | a*τ k ≤ |S k X-τ k/2|}) / τ k - -(a^2/2)| < ε ∧
        ∀ s : ℝ, s=1 ∨ s= -1 →
          |Real.log ((μ k).real {X | a*τ k ≤ s*(S k X-τ k/2)}) / τ k - -(a^2/2)| < ε := by
    obtain ⟨T,_,hT⟩ := poisson_ratio_sharp_log_tail_threshold hδ hδ' hε ha.2
    filter_upwards [hW.eventually hT,hn,hz,ht.eventually_ge_atTop T] with k hk hnk hzk htk
    exact hk _ hnk.1 hnk.2 _ hzk (i k) (j k) htk a ⟨ha.1,le_rfl⟩
  constructor
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [h ε hε] with k hk
    rw [Real.dist_eq]
    exact hk.1
  · intro s hs
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [h ε hε] with k hk
    rw [Real.dist_eq]
    exact hk.2 s hs

end NHBandPoisson
