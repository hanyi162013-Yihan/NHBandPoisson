module

public import NHBandPoisson.CrossoverCompactBridgeCubicCharacteristic

/-! The cubic under the genuine compact heat bridge converges to the
same Gaussian law as under the free steps, for any fixed local log. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 7500000 in
theorem exists_tendsto_crossoverCompactBridgeLinearCubic_with_variance
    (k : ℕ) (hk : 0<k) {δ q₀ τ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (ζ : G[k]→M[k]) (hζ : Measurable ζ) {ε : ℝ} (hε : 0<ε)
    (hExp : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val) :
    let L n := 1+l n+1
    let μ n : ProbabilityMeasure (Fin (L n)→G[k]) :=
      ⟨ginibreSpectralHeatBridge k (t n) (1+l n),isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _⟩
    ∃ σ : NNReal,
      (q₀=0 → (σ:ℝ)=crossoverCompactCriticalCubicVariance k) ∧
      Tendsto (fun n ↦ (μ n).map (fun x ↦ crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)))
        atTop (𝓝 ((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x))) := by
  intro L μ
  let T := τ/(2*(1-q₀)/3)
  have hT : 0<T := div_pos hτ (by linarith only [hδ,h₀'])
  have hT' : T<2*T := by linarith only [hT]
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [hl.eventually_ge_atTop j] with n hn
    dsimp only [L]
    omega
  have hTime : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T) := by
    have h := tendsto_crossoverCompactCriticalHeatTime hδ h₀' q hq (hBulk.mono fun _ h ↦ h.2)
      t L W hW hScale hRatio
    refine h.congr fun n ↦ ?_
    dsimp only [L]
    push_cast
    ring
  have hRange : ∀ᶠ n in atTop,T/2≤(l n+2:ℝ)*t n ∧ (l n+2:ℝ)*t n≤2*T := by
    filter_upwards [hTime.eventually (Ioi_mem_nhds (half_lt_self hT)),hTime.eventually_lt_const hT'] with n hn hm
    exact ⟨hn.le,hm.le⟩
  obtain ⟨A,_,B,_,hTot,_⟩ := exists_crossoverCompactCriticalStepBounds hδ q hBulk t ht L hL W hW hScale hRatio
  obtain ⟨χ,χ',εχ,εχ',hεχ,_,hεχ',_,hχ,hχ',hχExp,hχExp',hMid⟩ :=
    exists_tendsto_integral_crossoverCompactBridgeFreeCubic_sub_zero k hk hδ hδ' h₀ h₀' hτ
      q hq hBulk l hl t ht ht₀ W hW hScale hRatio 1 1 zero_lt_one zero_lt_one
  obtain ⟨χ₀,ε₀,σ,hε₀,_,hχ₀,_,_,hχ₀Exp,_,_,hVariance,hLaw⟩ :=
    exists_tendsto_crossoverCompactFreeHeatLinearCubic_with_variance k hk hδ hδ' h₀ h₀'
      q hq hBulk t ht ht₀ L hL W hW hScale hRatio 1 1 zero_lt_one zero_lt_one
  refine ⟨σ,hVariance,?_⟩
  let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
  let ν n : ProbabilityMeasure (Fin (L n)→G[k]) :=
    ⟨Measure.pi (fun _ : Fin (L n) ↦ η n),by
      let : IsProbabilityMeasure (η n) := isProbabilityMeasure_ginibreSpectralHeatStep k _ (ht n)
      infer_instance⟩
  let Z (z : G[k]→M[k]) (n : ℕ) (x : Fin (L n)→G[k]) := z ∘ x
  let F (z : G[k]→M[k]) (n : ℕ) (x : Fin (L n)→G[k]) :=
    crossoverCompactLinearCubicPhase (q n) (W n) (Z z n x)
  have hF {z : G[k]→M[k]} (hz : Measurable z) (n : ℕ) : Measurable (F z n) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp
      (measurable_pi_iff.mpr fun i ↦ hz.comp (measurable_pi_apply i))
  refine tendsto_probabilityMeasure_map_of_compactPhaseCharacter_sub_zero
    μ ν (F ζ) (F χ₀) (hF hζ) (hF hχ₀) _ hLaw ?_
  intro ξ
  have hCut := tendsto_measure_crossoverCompactBridgeLog_diff_zero k hk t ht ht₀ l
    (half_pos hT) ((half_lt_self hT).le.trans hT'.le) hRange ζ χ hε hεχ hExp hχExp
  have hCut' := tendsto_measure_crossoverCompactFreeHeatLog_diff_zero k hk t ht ht₀ L A hTot
    χ' χ₀ hεχ' hε₀ hχExp' (fun u hu ↦ (hχ₀Exp u hu).1)
  let J (ρ : ∀ n,ProbabilityMeasure (Fin (L n)→G[k])) (z : G[k]→M[k]) (n : ℕ) :=
    ∫ x,compactPhaseCharacter ξ (F z n x) ∂(ρ n:Measure _)
  have hChange
      (ρ : ∀ n,ProbabilityMeasure (Fin (L n)→G[k])) {z z' : G[k]→M[k]}
      (hz : Measurable z) (hz' : Measurable z')
      (hDiff : Tendsto (fun n ↦ (ρ n:Measure _) {x | Z z n x≠Z z' n x}) atTop (𝓝 0)) :
      Tendsto (fun n ↦ J ρ z n-J ρ z' n) atTop (𝓝 0) := by
    have hE := tendsto_integral_norm_compactPhaseCharacter_zero_of_readout_diff
      (fun n ↦ (ρ n:Measure _)) ξ (Z z) (Z z')
      (fun n ↦ crossoverCompactLinearCubicPhase (q n) (W n)) (hF hz) (hF hz') hDiff
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hE
    rw [dist_zero_right]
    exact norm_integral_compactPhaseCharacter_sub_le (ρ n:Measure _) ξ (hF hz n) (hF hz' n)
  have h := ((hChange μ hζ hχ hCut).add (hMid ξ)).add (hChange ν hχ' hχ₀ hCut')
  simp only [add_zero] at h
  refine h.congr fun n ↦ ?_
  change (J μ ζ n-J μ χ n)+(J μ χ n-J ν χ' n)+(J ν χ' n-J ν χ₀ n)=J μ ζ n-J ν χ₀ n
  ring

theorem exists_tendsto_crossoverCompactBridgeLinearCubic
    (k : ℕ) (hk : 0<k) {δ q₀ τ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (ζ : G[k]→M[k]) (hζ : Measurable ζ) {ε : ℝ} (hε : 0<ε)
    (hExp : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val) :
    let L n := 1+l n+1
    let μ n : ProbabilityMeasure (Fin (L n)→G[k]) :=
      ⟨ginibreSpectralHeatBridge k (t n) (1+l n),isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _⟩
    ∃ σ : NNReal,
      Tendsto (fun n ↦ (μ n).map (fun x ↦ crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)))
        atTop (𝓝 ((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x))) := by
  intro L μ
  obtain ⟨σ,_,h⟩ := exists_tendsto_crossoverCompactBridgeLinearCubic_with_variance
    k hk hδ hδ' h₀ h₀' hτ q hq hBulk l hl t ht ht₀ W hW hScale hRatio ζ hζ hε hExp
  exact ⟨σ,h⟩

end NHBandPoisson
