module

public import NHBandPoisson.PathScoreRegularity
public import NHBandPoisson.Scores
public import NHBandPoisson.MassEnergyScores

/-! The small-score bounds for rings and ordinary paths. Log increments
encode ratios of neighboring positive block masses. -/

@[expose] public section

namespace NHBandPoisson

private theorem exp_mem_ratio_bounds {y : ℝ} (h : |y|≤Real.log 20) :
    Real.exp y∈Set.Icc (1/20:ℝ) 20 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h₀ := Real.exp_le_exp.mpr hl
  have h₁ := Real.exp_le_exp.mpr hu
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<20),← one_div] at h₀
  rw [Real.exp_log (by norm_num : (0:ℝ)<20)] at h₁
  exact ⟨h₀,h₁⟩

/-- **Lemma 6.1.** Uniform ratio control, the ring increment bound,
geometric decay away from the endpoints on paths, and a uniform
positive vertex margin on sufficiently long paths. -/
theorem lemma6_1 {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ (g₀ C c τ : ℝ) (R : ℕ), 0<g₀ ∧ 0<C ∧ 0<c ∧ 0<τ ∧ τ<1 ∧
      (∀ (ℓ : ℕ) (q g : ℝ) (y : Fin ℓ → ℝ),
        0≤q → q≤1-δ → 0≤g → g≤g₀ → (∀ i,|periodicScore q y i|≤g) →
        (∀ i,Real.exp (y i)∈Set.Icc (1/20:ℝ) 20) ∧ (∀ i,|y i|≤C*g)) ∧
      (∀ (n : ℕ) (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) (t g : ℝ),
        0≤t → t≤1-δ → (∀ j,0≤q j ∧ q j≤1-δ) →
        (∀ j,j≠Fin.last n → q j=t) → 0≤g → g≤g₀ →
        (∀ i,|openPathEdgeScore q y i|≤g) →
        (∀ i,Real.exp (y i)∈Set.Icc (1/20:ℝ) 20) ∧
        (∀ i,|y i|≤C*(g+τ^pathBondDepth i)) ∧
        (R≤n+1 → ∀ j,c≤openPathVertexMargin q y j)) := by
  obtain ⟨d,ε,c,hε,hc,hReg⟩ := exists_openPath_regular_of_small_scores hδ hδ'
  let τ : ℝ := 14/(14+δ/1000)
  let K : ℝ := Real.log 20
  let C : ℝ := max (1000/δ) K
  let g₀ : ℝ := min ε (min (1/4) (δ*K/500))
  have hK : 0<K := Real.log_pos (by norm_num)
  have hC : 0<C := (by positivity : 0<1000/δ).trans_le (le_max_left _ _)
  have hg₀ : 0<g₀ := lt_min hε (lt_min (by norm_num) (by positivity))
  have hτ : 0<τ := by unfold τ; positivity
  have hτ' : τ<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hgε : g₀≤ε := min_le_left _ _
  have hgq : g₀≤1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hgK : g₀≤δ*K/500 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g₀,C,c,τ,2*d+3,hg₀,hC,hc,hτ,hτ',?_,?_⟩
  · intro ℓ q g y hq hq' hg hg' hs
    have h := periodic_increment_le_of_scores hδ hq hq' (hg'.trans hgq) y hs
    have hb : 500*g/δ≤K := by
      apply (div_le_iff₀ hδ).mpr
      have hG := hg'.trans hgK
      linarith only [hG]
    refine ⟨fun i ↦ exp_mem_ratio_bounds ((h i).trans hb),fun i ↦ (h i).trans ?_⟩
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (by norm_num : (500:ℝ)≤1000) hδ.le).trans (le_max_left _ _)) hg
  · intro n q y t g ht ht' hq hq' hg hg' hs
    have hq₁ (j : Fin (n+1)) : q j≤1 := (hq j).2.trans (by linarith)
    have hB := openPath_abs_increment_le_logTwenty q y (fun j ↦ (hq j).1) hq₁
      (fun i ↦ (hs i).trans (hg'.trans hgq))
    have hI := openPath_increment_le_of_scores q y hδ ht ht' (fun j ↦ (hq j).1)
      hq₁ hq' hg (hg'.trans hgq) hs
    refine ⟨fun i ↦ exp_mem_ratio_bounds (hB i),fun i ↦ (hI i).trans ?_,?_⟩
    · apply max_le
      · calc
          _ ≤ C*g := mul_le_mul_of_nonneg_right (le_max_left _ _) hg
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hτ.le _)) hC.le
      · calc
          _ ≤ C*τ^pathBondDepth i := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hτ.le _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg) hC.le
    · intro hLength
      exact (hReg n (by omega) q y t ht ht' hq hq'
        (fun i ↦ (hs i).trans (hg'.trans hgε))).2

/-- The same statement written directly in the positive block masses. -/
theorem lemma6_1_massProfiles {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ (g₀ C c τ : ℝ) (R : ℕ), 0<g₀ ∧ 0<C ∧ 0<c ∧ 0<τ ∧ τ<1 ∧
      (∀ (ℓ : ℕ) (q g : ℝ) (μ : Fin ℓ → ℝ), (∀ i,0<μ i) →
        0≤q → q≤1-δ → 0≤g → g≤g₀ → (∀ i,|ringMassEnergyScore q μ i|≤g) →
        (∀ i,μ (finRotate ℓ i)/μ i∈Set.Icc (1/20:ℝ) 20) ∧
        (∀ i,|Real.log (μ (finRotate ℓ i))-Real.log (μ i)|≤C*g)) ∧
      (∀ (n : ℕ) (q μ : Fin (n+1) → ℝ) (t g : ℝ), (∀ j,0<μ j) →
        0≤t → t≤1-δ → (∀ j,0≤q j ∧ q j≤1-δ) →
        (∀ j,j≠Fin.last n → q j=t) → 0≤g → g≤g₀ →
        (∀ i,|openPathMassEnergyScore q μ i|≤g) →
        (∀ i : Fin n,μ i.succ/μ i.castSucc∈Set.Icc (1/20:ℝ) 20) ∧
        (∀ i,|openPathMassLogIncrements μ i|≤C*(g+τ^pathBondDepth i)) ∧
        (R≤n+1 → ∀ j,c≤openPathMassEnergyMargin q μ j)) := by
  obtain ⟨g₀,C,c,τ,R,hg₀,hC,hc,hτ,hτ',hRing,hPath⟩ := lemma6_1 hδ hδ'
  refine ⟨g₀,C,c,τ,R,hg₀,hC,hc,hτ,hτ',?_,?_⟩
  · intro ℓ q g μ hμ hq hq' hg hg' hs
    let y := logMassIncrements (fun i ↦ Real.log (μ i))
    have hScore i : periodicScore q y i=ringMassEnergyScore q μ i :=
      periodicScore_logMassIncrements_eq_massEnergyScore q μ hμ i
    obtain ⟨hr,hy⟩ := hRing ℓ q g y hq hq' hg hg' (fun i ↦ by rw [hScore]; exact hs i)
    refine ⟨fun i ↦ ?_,hy⟩
    simpa only [y,logMassIncrements,Real.exp_sub,Real.exp_log (hμ _)] using hr i
  · intro n q μ t g hμ ht ht' hq hq' hg hg' hs
    let y := openPathMassLogIncrements μ
    have hScore i : openPathEdgeScore q y i=openPathMassEnergyScore q μ i :=
      openPathEdgeScore_eq_massEnergyScore q μ hμ i
    obtain ⟨hr,hy,hm⟩ := hPath n q y t g ht ht' hq hq' hg hg'
      (fun i ↦ by rw [hScore]; exact hs i)
    refine ⟨fun i ↦ ?_,hy,fun h j ↦ ?_⟩
    · simpa only [y,openPathMassLogIncrements,Real.exp_sub,Real.exp_log (hμ _)] using hr i
    · rw [← openPathVertexMargin_eq_massEnergyMargin q μ hμ]
      exact hm h j

end NHBandPoisson
