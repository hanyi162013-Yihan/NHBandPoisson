module

public import NHBandPoisson.CrossoverCenterGaussianMomentNormalizer
public import NHBandPoisson.CrossoverCenterCompactWidthNormalizer

/-! The Gaussian moment ratio and compact tangent width correction
cancel at the critical aspect ratio. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossoverCenterGaussianMomentRatio_mul_widthNormalizer
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let N n := W n*(l n+1)
    Tendsto (fun n ↦ (ginibreDenseMoment ((W n-k)*(l n+1)) k (N n)/
      ginibreDenseMoment (N n-k) k (N n))*
        (((W n-k:ℕ):ℝ)/(W n:ℝ))^((k:ℝ)^2*(l n:ℝ)/2)) atTop (𝓝 1) := by
  intro N
  have h₁ := tendsto_crossoverCenterComplementaryGaussianMomentRatio k l W hl hW hWidth hRatio
  have h₂ := tendsto_crossoverCenterCompactWidthNormalizer k l (fun n ↦ (W n:ℝ)) hWidth hRatio
  have h := h₁.mul h₂
  rw [← Real.exp_add,show τ*(k:ℝ)^3/2+(-τ*(k:ℝ)^3/2)=0 by ring,Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [hWidth.eventually_ge_atTop (k:ℝ)] with n hn
  have hk : k≤W n := by exact_mod_cast hn
  have hw : (W n:ℝ)≠0 := by exact_mod_cast (hW n).ne'
  have hBase : 1-(k:ℝ)/(W n:ℝ)=((W n-k:ℕ):ℝ)/(W n:ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp [hw]
  rw [hBase]

end NHBandPoisson
