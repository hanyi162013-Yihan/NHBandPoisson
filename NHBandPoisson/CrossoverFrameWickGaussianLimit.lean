module

public import NHBandPoisson.CrossoverFrameWickGaussianApproximation
public import NHBandPoisson.CrossoverFiniteRangeChannelWickCLT
public import NHBandPoisson.CrossoverGaussianApproximationSecondMoment

/-! The full positive Wick score has a centered Gaussian limit
under the unrestricted cyclic Gaussian innovations at every fixed rank. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ProbabilityTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "μ[" k "," L "]" => Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)

set_option maxHeartbeats 8500000 in
theorem exists_gaussianLimit_and_secondMoment_crossoverNormalizedFrameWickSum (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    let w n := crossoverScalarARWeight (q n) (L n)
    ∃ σ : ℝ≥0,
      TendstoInDistribution (fun n ↦ crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n) (w n) (L n))
        atTop (id : ℝ → ℝ) (fun n ↦ μ[k,L n]) (gaussianReal 0 σ) ∧
      Tendsto (fun n ↦ ∫ x,(crossoverNormalizedFrameWickSum (k := k) (L := L n)
        (q n) (w n) (L n) x)^2 ∂μ[k,L n]) atTop (𝓝 (σ:ℝ)) := by
  intro w
  classical
  let _ : Nonempty K[k] := ⟨Sum.inl 0⟩
  let w₀ := crossoverScalarInfiniteARWeight q₀
  let D := 12 / δ^2
  let μ (n : ℕ) := μ[k,L n]
  let X (n : ℕ) := crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n) (w n) (L n)
  let Z (m n : ℕ) := crossoverNormalizedFrameWickSum (k := k) (L := L n) q₀ w₀ m
  have hLPX (n : ℕ) : MemLp (X n) 2 (μ n) := memLp_crossoverNormalizedFrameWickSum _ _ _
  have hLPZ (m n : ℕ) : MemLp (Z m n) 2 (μ n) := memLp_crossoverNormalizedFrameWickSum _ _ _
  obtain ⟨M, hM, hBd⟩ := exists_sum_abs_crossoverCubicWickComponentCoefficient_le k
  have hW (m : ℕ) : (∑ j ∈ Finset.range m, |w₀ j|) ≤ D := by
    have hw := tendsto_crossoverScalarARWeight hδ hδ' h₀ h₀' q hq hBulk L hL
    apply le_of_tendsto (tendsto_finsetSum _ fun j _ ↦ (hw j).abs)
    filter_upwards [hBulk, hL.eventually_ge_atTop m, hL.eventually_gt_atTop 0] with n hB hm hn
    have h := sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ' hB.2 hn (Nat.zero_le _)
    simp only [Nat.Ico_zero_eq_range, pow_zero, mul_one] at h
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ ↦ abs_nonneg _)).trans h
  have hZ (m : ℕ) : ∃ σ : ℝ≥0, (σ : ℝ) ≤ 18*(M*D^3)^2 ∧
      TendstoInDistribution (Z m) atTop (id : ℝ → ℝ) μ (gaussianReal 0 σ) ∧
      Tendsto (fun n ↦ ∫ x,(Z m n x)^2 ∂μ n) atTop (𝓝 (σ:ℝ)) := by
    let B := crossoverCubicWickTerms k (Finset.range m)
    let c := crossoverCubicWickCoefficient (k := k) q₀ w₀
    obtain ⟨σ, hσ, hT, hMoment⟩ := exists_gaussianLimit_and_secondMoment_crossoverFiniteRangeChannelWickSum
      m B crossoverCubicWickLag crossoverCubicWickLabel c
      (fun _ hb r ↦ crossoverCubicWickLag_le hb r)
    have hζ : ∀ n, Z m n = crossoverNormalizedChannelWickSumOn B crossoverCubicWickLag crossoverCubicWickLabel
        c Finset.univ := fun n ↦ (funext (crossoverNormalizedChannelWickSumOn_frame _ _ _ _)).symm
    refine ⟨σ, hσ.trans ?_, ?_⟩
    · unfold B c
      rw [sum_abs_crossoverCubicWickCoefficient]
      have hc := hBd q₀ h₀ (h₀'.trans (sub_le_self _ hδ.le))
      gcongr
      exact hW m
    · have hZe : Z m = fun n ↦ crossoverNormalizedChannelWickSumOn (L := L n) B
          crossoverCubicWickLag crossoverCubicWickLabel c Finset.univ := funext hζ
      rw [hZe]
      exact ⟨⟨fun n ↦ hT.forall_aemeasurable (L n), measurable_id.aemeasurable,hT.tendsto.comp hL⟩,
        hMoment.comp hL⟩
  choose v hv hCLT hMoment using hZ
  obtain ⟨ε, hε, hApprox⟩ := exists_crossoverFrameWick_frozenLag_sq_error k hδ hδ' h₀ h₀'
    q hq hBulk L hL
  obtain ⟨σ, _, hσ, hSecond⟩ := exists_gaussianLimit_and_secondMoment_of_L2_approximations μ X Z hLPX hLPZ v
    (18*(M*D^3)^2).toNNReal (fun m ↦ by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono (hv m))
    hCLT hMoment ε hε hApprox
  exact ⟨σ, hσ,hSecond⟩

theorem exists_tendstoInDistribution_crossoverNormalizedFrameWickSum (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    let w n := crossoverScalarARWeight (q n) (L n)
    ∃ σ : ℝ≥0,
      TendstoInDistribution (fun n ↦ crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n) (w n) (L n))
        atTop (id : ℝ → ℝ) (fun n ↦ μ[k,L n]) (gaussianReal 0 σ) := by
  intro w
  obtain ⟨σ,hσ,_⟩ := exists_gaussianLimit_and_secondMoment_crossoverNormalizedFrameWickSum k
    hδ hδ' h₀ h₀' q hq hBulk L hL
  exact ⟨σ,hσ⟩

end NHBandPoisson
