module

public import NHBandPoisson.CrossoverChannelFilteredOpenGridApproximation
public import NHBandPoisson.CrossoverFrameWickBrownianPathProduct
public import NHBandPoisson.ParameterizedProbabilityMeasureTransform

/-! In critical physical units the positive Wick score and the
filtered free Gaussian paths have independent limiting laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "P[" k "]" => K[k] → C(unitInterval,ℝ)

def crossoverFrameWickActionWithOpenPath {k l : ℕ} (q W : ℝ)
    (x : Fin (l+1) × K[k] → ℝ) : ℝ × P[k] :=
  let L := l+1
  let w := crossoverScalarARWeight q L
  let s := Real.sqrt ((L:ℝ)/W)
  (s * crossoverNormalizedFrameWickSum q w L x, s • crossoverChannelFilteredOpenPath l q x)

set_option maxHeartbeats 14000000 in
theorem exists_tendsto_crossoverFrameWickActionWithOpenPath_with_variance (k : ℕ)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ)
    (hRatio : Tendsto (fun n ↦ ((l n+1 : ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let μ n := crossoverChannelGaussianProbability K[k] (l n+1)
    let Q := crossoverUnitBrownianOpenPathProductLaw K[k]
    ∃ σ : ℝ≥0, (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧
      Tendsto (fun n ↦ (μ n).map (crossoverFrameWickActionWithOpenPath (q n) (W n)))
      atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod
        (Q.map (fun x : P[k] ↦ (Real.sqrt τ * crossoverOpenGaussianScale q₀) • x)))) := by
  intro μ Q
  classical
  let L n := l n+1
  let s n := Real.sqrt ((L n:ℝ)/W n)
  let c n := crossoverOpenGaussianScale (q n)
  let s₀ := Real.sqrt τ
  let c₀ := crossoverOpenGaussianScale q₀
  let X n := crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n) (crossoverScalarARWeight (q n) (L n)) (L n)
  let I n := crossoverChannelIidOpenPath (I := K[k]) (l n)
  let H n := crossoverChannelFilteredOpenPath (I := K[k]) (l n) (q n)
  let F (n : ℕ) (x : Fin (L n) × K[k] → ℝ) : ℝ × P[k] := (X n x, I n x)
  let Y n := crossoverFrameWickActionWithOpenPath (k := k) (l := l n) (q n) (W n)
  let A (p : (ℝ×ℝ) × (ℝ×P[k])) := (p.1.1*p.2.1, p.1.2 • p.2.2)
  let Z (n : ℕ) (x : Fin (L n) × K[k] → ℝ) := A ((s n,s n*c n),F n x)
  have hA : Continuous A := by unfold A; fun_prop
  have hs : Tendsto s atTop (𝓝 s₀) := (Real.continuous_sqrt.tendsto _).comp hRatio
  have hc : Tendsto c atTop (𝓝 c₀) :=
    (continuousAt_crossoverOpenGaussianScale (by linarith only [hδ,h₀'])).tendsto.comp hq
  obtain ⟨σ,hVariance,hF⟩ := exists_tendsto_crossoverFrameWick_brownianOpenPath_productLaw_with_variance k
    hδ hδ' h₀ h₀' q hq hBulk l hl
  let G := zeroMeanGaussianLaw σ
  let P := ((G.map (fun x : ℝ ↦ s₀*x)).prod (Q.map (fun x : P[k] ↦ (s₀*c₀) • x)))
  have hP : (G.prod Q).map (fun p ↦ A ((s₀,s₀*c₀),p)) = P := by
    change (G.prod Q).map (Prod.map (fun x : ℝ ↦ s₀*x) (fun x : P[k] ↦ (s₀*c₀) • x)) = _
    have h₁ : Measurable (fun x : ℝ ↦ s₀*x) := measurable_const.mul measurable_id
    have h₂ : Measurable (fun x : P[k] ↦ (s₀*c₀) • x) := (continuous_const_smul _).measurable
    exact (ProbabilityMeasure.map_prod_map G Q h₁ h₂).symm
  have hX (n : ℕ) : Measurable (X n) := by
    let B := crossoverCubicWickTerms k (Finset.range (L n))
    have he : crossoverNormalizedChannelWickSumOn (L := L n) B crossoverCubicWickLag crossoverCubicWickLabel
        (crossoverCubicWickCoefficient (q n) (crossoverScalarARWeight (q n) (L n))) Finset.univ = X n :=
      funext (crossoverNormalizedChannelWickSumOn_frame _ _ _ _)
    rw [← he]
    exact measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hFm (n : ℕ) : Measurable (F n) := (hX n).prodMk (continuous_crossoverChannelIidOpenPath _).measurable
  have hZ (n : ℕ) : Measurable (Z n) :=
    (hA.comp (continuous_const.prodMk continuous_id)).measurable.comp (hFm n)
  have hY (n : ℕ) : Measurable (Y n) := by
    change Measurable (fun x ↦ (s n*X n x, s n • H n x))
    have hH : Measurable (H n) := measurable_crossoverChannelFilteredOpenPath _ _
    exact ((hX n).const_mul (s n)).prodMk ((continuous_const_smul (s n)).measurable.comp hH)
  have hLaw : Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 P) := by
    have h := (continuous_probabilityMeasure_map_of_joint_continuous hA).continuousAt.tendsto.comp
      ((hs.prodMk_nhds (hs.mul hc)).prodMk_nhds hF)
    change Tendsto (fun n ↦ ((μ n).map (F n)).map (fun p ↦ A ((s n,s n*c n),p))) atTop
      (𝓝 ((G.prod Q).map (fun p ↦ A ((s₀,s₀*c₀),p)))) at h
    rw [hP] at h
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map ((hA.comp (continuous_const.prodMk continuous_id)).measurable) (hFm n)
  have hTail (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (μ n : Measure (Fin (L n) × K[k] → ℝ)).real {x | ε<dist (Y n x) (Z n x)}) atTop (𝓝 0) := by
    let M := s₀+1
    have hM : 0<M := by dsimp [M,s₀]; positivity
    have hS : ∀ᶠ n in atTop, s n ≤ M := hs.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)
    have hh := tendsto_measureReal_crossoverChannelFilteredOpenPath_error K[k] l hl hδ hδ' q hBulk (div_pos hε hM)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hS] with n hn
    refine measureReal_mono fun x hx ↦ ?_
    change ε<dist (Y n x) (Z n x) at hx
    have hD : dist (Y n x) (Z n x) = s n * dist (H n x) (c n • I n x) := by
      change dist (s n*X n x, s n • H n x) (s n*X n x, (s n*c n) • I n x) = _
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, ← smul_smul, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← dist_eq_norm]
    rw [hD] at hx
    change ε/M < dist (H n x) (c n • I n x)
    apply (div_lt_iff₀ hM).2
    simpa only [mul_comm M] using hx.trans_le (mul_le_mul_of_nonneg_right hn dist_nonneg)
  exact ⟨σ,hVariance,tendsto_probabilityMeasure_map_of_coupling_tail μ hZ hY hLaw (fun ε hε ↦ by
    simpa only [dist_comm] using hTail ε hε)⟩

theorem exists_tendsto_crossoverFrameWickActionWithOpenPath (k : ℕ)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ)
    (hRatio : Tendsto (fun n ↦ ((l n+1 : ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let μ n := crossoverChannelGaussianProbability K[k] (l n+1)
    let Q := crossoverUnitBrownianOpenPathProductLaw K[k]
    ∃ σ : ℝ≥0, Tendsto (fun n ↦ (μ n).map (crossoverFrameWickActionWithOpenPath (q n) (W n)))
      atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod
        (Q.map (fun x : P[k] ↦ (Real.sqrt τ * crossoverOpenGaussianScale q₀) • x)))) := by
  intro μ Q
  obtain ⟨σ,_,h⟩ := exists_tendsto_crossoverFrameWickActionWithOpenPath_with_variance k hδ hδ' h₀ h₀' q hq hBulk l hl W hRatio
  exact ⟨σ,h⟩

end NHBandPoisson
