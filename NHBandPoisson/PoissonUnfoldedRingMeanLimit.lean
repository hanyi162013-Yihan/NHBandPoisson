module

public import NHBandPoisson.UnfoldedRingMeanError
public import NHBandPoisson.PoissonUnfoldedMeanDensityLimit

/-! The unfolded first moment converges to planar Lebesgue intensity
along every sequence of bulk centers on the scale of Theorem 1.4. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1300000 in
theorem poisson_unfoldedRingTest_tendsto
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ, 0<W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ, 0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2), (finiteRingDensity W L z).toReal≤C)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hZ : ∀ n, z n∈bulk δ)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {f : ℂ → ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f)
    (hf₀ : ∀ w, 0≤f w) (hf₁ : ∀ w, f w≤1) :
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      ∑ j, f ((s n:ℂ)*(orderedEigenvalues A j-z n)) ∂matrixLaw (W n) (L n))
      atTop (𝓝 (∫ u : ℂ, f u)) := by
  intro s
  let ν (n : ℕ) := bulkMeanDensityLimit (W n) (z n)
  let I : ℝ := ∫ u : ℂ, f u
  have hI : 0≤I := integral_nonneg hf₀
  have hν (n : ℕ) : c≤ν n := hLower (W n) (Nat.succ_le_iff.mp (hW n)) (z n) (hZ n)
  obtain ⟨R,hR,hSupport⟩ := hCpt.isBounded.subset_ball_lt 0 (0:ℂ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let γ := ε*c/(2*(1+I))
  have hγ : 0<γ := by unfold γ; positivity
  have hRank := poisson_unfoldedRingDensity_approximation hδ hδ' hc hC hB hLower hUpper
    W L hW hL hN h hR.le hγ
  filter_upwards [hRank] with n hn
  have hWn : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hLn : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hNn : (0:ℝ)<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hWn hLn
  have hs : 0<s n := Real.sqrt_pos_of_pos (mul_pos hNn (hc.trans_le (hν n)))
  have hsN : s n^2=(((W n*L n:ℕ):ℝ))*ν n :=
    Real.sq_sqrt (mul_nonneg hNn.le (hc.le.trans (hν n)))
  have hTest (u : ℂ) (hu : f u≠0) :
      |(finiteRingDensity (W n) (L n) (z n+u/(s n:ℂ))).toReal-ν n|≤γ :=
    (hn (z n) (hZ n) u (ball_subset_closedBall
      (hSupport (subset_tsupport _ (Function.mem_support.mpr hu))))).le
  have hError := abs_integral_unfoldedRingTest_sub_le_of_density hWn hLn hs
    (hc.trans_le (hν n)) hγ.le hsN (z n) hf hCpt hf₀ hf₁ hTest
  have hBound : γ/ν n*I≤ε/2 := by
    calc
      _ ≤ γ/c*I :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hγ.le hc (hν n)) hI
      _ = (ε/2)*(I/(1+I)) := by unfold γ; field_simp
      _ ≤ ε/2 := by
        have hFrac : I/(1+I)≤1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact (mul_le_mul_of_nonneg_left hFrac (by positivity : 0≤ε/2)).trans_eq (mul_one _)
  rw [Real.dist_eq]
  exact (hError.trans hBound).trans_lt (by linarith)

end NHBandPoisson
