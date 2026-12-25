module

public import NHBandPoisson.PoissonResidueMean

/-! Section 7.3, Step 6. The prefactor-free estimate (6.4) makes
the mean number of misses vanish, even for arbitrarily slow divergence
of the aspect ratio. The test scale may depend on the moving center. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 1000000 in
theorem poisson_miss_normalization_le
    {W L : ℕ} (hW : 1≤W) (hL : 1≤L)
    {t ρ c a E V : ℝ} (hρ : 0<ρ) (hc : 0<c) (ha : 0<a)
    (ht : a*Real.sqrt ((W*L:ℕ):ℝ)≤t) (hE : 0≤E) (hV : 0≤V) :
    (Real.pi*ρ*t*Real.sqrt 3*c^2*W)⁻¹*(((W*L:ℕ):ℝ)*(E*V)) ≤
      poissonAspectRoot W L*E*(V/(Real.pi*ρ*a*Real.sqrt 3*c^2)) := by
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W from hW)
  have hN : (0:ℝ)<((W*L:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hW hL
  let x := Real.sqrt ((W*L:ℕ):ℝ)
  have hx : 0<x := Real.sqrt_pos_of_pos hN
  have htx : a*x≤t := ht
  calc
    _ ≤ (Real.pi*ρ*(a*x)*Real.sqrt 3*c^2*W)⁻¹*(((W*L:ℕ):ℝ)*(E*V)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (inv_anti₀ (by positivity))
      gcongr
    _ = _ := by
      change _=x/(W:ℝ)*E*_
      have hx' : ((W*L:ℕ):ℝ)=x^2 := (Real.sq_sqrt hN.le).symm
      rw [hx']
      field_simp

/-- The expectation of the measurable majorant converges to zero. This
statement explicitly retains the needed per-column estimate as a hypothesis. -/
theorem tendsto_poissonMissBound_of_column_decay
    {W L : ℕ→ℕ} (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ))
    (P : ∀ n,OpenPathPartition (L n))
    (core : ∀ n,∀ j : (P n).Leaf,Finset (Site (W n) ((P n).leafLength j)))
    (z : ℕ→ℂ) (t : ℕ→ℝ) {R ρ c a : ℝ} (hρ : 0<ρ) (hc : 0<c) (ha : 0<a)
    (ht : ∀ᶠ n in atTop,a*Real.sqrt ((W n*L n:ℕ):ℝ)≤t n)
    {d C D : ℝ} (hd : 0<d) (hC : 0≤C) (hD : 0≤D)
    (hCol : ∀ᶠ n in atTop,∀ j,∀ i∈core n j,∀ u∈ball (0:ℂ) (R+1),
      (∫⁻ X,(P n).poissonLeafColumn j i (z n) (t n) X u ∂matrixLaw (W n) (L n))≤
        ENNReal.ofReal (C*Real.exp (-d*(poissonCoreDepth (W n) (L n):ℝ)/W n)+D/(W n:ℝ))) :
    Tendsto (fun n ↦ ∫⁻ X,(P n).poissonMissBound (core n) (z n) (t n) R ρ c X
      ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  let V := volume.real (ball (0:ℂ) (R+1))
  have hv : 0≤V := measureReal_nonneg
  have h := (tendsto_poissonNear_column_error hW hL hb hNear hd C D).mul_const
    (V/(Real.pi*ρ*a*Real.sqrt 3*c^2))
  rw [zero_mul] at h
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  rw [ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [ht,hCol] with n hn hX
  have hE : 0≤C*Real.exp (-d*(poissonCoreDepth (W n) (L n):ℝ)/W n)+D/(W n:ℝ) := by positivity
  exact ((P n).lintegral_poissonMissBound_le (core n) (z n) (t n) R ρ c hE hX).trans
    (ENNReal.ofReal_le_ofReal (poisson_miss_normalization_le (hW n) (hL n) hρ hc ha hn hE hv))

end NHBandPoisson
