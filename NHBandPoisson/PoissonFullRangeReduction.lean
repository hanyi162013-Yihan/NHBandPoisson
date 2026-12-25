module

public import NHBandPoisson.PoissonFullRangeScale
public import NHBandPoisson.PoissonTheoremV64

/-! Theorem 1.3, expanded paper. Separate the part already covered by the
old theorem from (6.3). Widths and centers may oscillate between regimes.
The fixed-density and growing-width conclusions use the same limiting law. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

/-- Only the case (6.3) of the Laplace functional remains after the old
theorem. This hypothesis asks for convergence along individual centers. -/
def PoissonNearCriticalLaplace : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ (W L : ℕ→ℕ) (z : ℕ→ℂ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
    Tendsto W atTop atTop →
    Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop →
    (∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) →
    ∀ f : ℂ→ℝ, Continuous f → HasCompactSupport f → (∀ w,0≤f w) →
    Tendsto (fun n ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) (z n) f)
      atTop (𝓝 (unitPlanarPoissonLaplace f))

/-- No logarithm or restriction on the relative growth of log N and N/W². -/
def PoissonFullRangeLaplace : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ (W L : ℕ→ℕ), (∀ n,1≤W n) → (∀ n,1≤L n) →
    Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ f : ℂ→ℝ, Continuous f → HasCompactSupport f → (∀ w,0≤f w) →
    TendstoUniformlyOn (fun n z ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f)
      (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)

theorem tendsto_length_of_poissonAspectRoot {W L : ℕ→ℕ} (hW : ∀ n,1≤W n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop) :
    Tendsto L atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine tendsto_atTop_mono ?_ ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp hb)
  intro n
  dsimp only [Function.comp_apply]
  rw [poissonAspectRoot_sq (hW n)]
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hW n)

set_option maxHeartbeats 1200000 in
theorem poissonFullRangeLaplace_of_near (hOld : Theorem1_4)
    (hNear : PoissonNearCriticalLaplace) : PoissonFullRangeLaplace := by
  classical
  obtain ⟨ν,hν,hOld⟩ := hOld
  intro δ hδ hδ' W L hW hL h f hf hCpt hf₀
  have hb := tendsto_poissonAspectRoot hW hL h
  have hl := tendsto_length_of_poissonAspectRoot hW hb
  have hN : Tendsto (fun n ↦ W n*L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ (hW n)) hl
  have hEq (n : ℕ) (z : ℂ) (hz : z∈bulk δ) : ν (W n) z=bulkMeanDensityLimit (W n) z :=
    tendsto_nhds_unique ((hν _ (hW n) δ hδ hδ').tendsto_at hz)
      ((isBulkMeanDensity_bulkMeanDensityLimit _ (hW n) δ hδ hδ').tendsto_at hz)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let bad (n : ℕ) := 4≤L n ∧ ∃ z∈bulk δ, ε≤dist (unitPlanarPoissonLaplace f)
    (ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f)
  let near (n : ℕ) := poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)
  by_contra hFail
  have hBad : ∃ᶠ n in atTop,(bad n ∧ near n) ∨ (bad n ∧ ¬near n) := by
    apply ((not_eventually.mp hFail).and_eventually (hl.eventually_ge_atTop 4)).mono
    rintro n ⟨hn,h₄⟩
    push Not at hn
    exact or_iff_not_imp_left.mpr fun h₁ ↦ ⟨⟨h₄,hn⟩,fun h₂ ↦ h₁ ⟨⟨h₄,hn⟩,h₂⟩⟩
  rcases frequently_or_distrib.mp hBad with h₁ | h₂
  · obtain ⟨φ,hφ,hbφ⟩ := exists_seq_forall_of_frequently h₁
    choose z hz hbad using fun n ↦ (hbφ n).1.2
    have hNearφ : ∀ n,poissonAspectRoot ((W ∘ φ) n) ((L ∘ φ) n)^3≤((W ∘ φ) n:ℝ) :=
      fun n ↦ (hbφ n).2
    have hGrow := tendsto_width_of_poissonAspectRoot_near (hb.comp hφ) hNearφ
    have hLim := hNear δ hδ hδ' (W ∘ φ) (L ∘ φ) z (fun n ↦ hW (φ n))
      (fun n ↦ (hbφ n).1.1) hz hGrow (hb.comp hφ) hNearφ f hf hCpt hf₀
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hLim ε hε).exists
    exact (not_lt_of_ge (hbad n)) (by rw [dist_comm]; exact hn)
  · obtain ⟨φ,hφ,hbφ⟩ := exists_seq_forall_of_frequently h₂
    have hs := tendsto_oldPoissonScale_of_far (W:=W ∘ φ) (L:=L ∘ φ)
      (fun n ↦ hW (φ n)) (fun n ↦ hL (φ n)) (hN.comp hφ) (fun n ↦ (hbφ n).2)
    have hU := (hOld δ hδ hδ').2 (W ∘ φ) (L ∘ φ) (fun n ↦ hW (φ n))
      (fun n ↦ (hbφ n).1.1) (hN.comp hφ) hs f hf hCpt hf₀
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hU ε hε).exists
    obtain ⟨z,hz,hbad⟩ := (hbφ n).1.2
    have hgood := hn z hz
    simp only [Function.comp_apply,ringSpectralLaplace,hEq (φ n) z hz] at hgood
    exact (not_lt_of_ge hbad) hgood

theorem tendsto_unfoldedPoisson_fullRange (hLap : PoissonFullRangeLaplace)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ} {z : ℕ→ℂ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n) (hz : ∀ n,z n∈bulk δ)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) := by
  apply PlanarVagueMeasure.tendsto_of_laplace unitPlanarPoissonLaw_innerRegular
  intro f
  simp_rw [integral_ringSpectralPointProcessLaw_laplace,integral_unitPlanarPoissonLaw_laplace]
  have hU := hLap δ hδ hδ' W L hW hL h f.val f.val.continuous f.val.hasCompactSupport f.property
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) ε hε] with n hn
  simpa only [dist_comm] using hn (z n) (hz n)

theorem tendsto_sqrtSizePoisson_fullRange (hLap : PoissonFullRangeLaplace)
    (hDensity : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ} {z : ℕ→ℂ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n) (hz : ∀ n,z n∈bulk δ)
    (hGrow : Tendsto W atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  tendsto_sqrtSizeSpectrum_of_density_limit (fun n ↦ matrixLaw (W n) (L n))
    (fun n ↦ bulkMeanDensityLimit (W n) (z n)) z
    (tendsto_bulkDensity_of_growingWidthRate hDensity hδ hδ' hGrow hz)
    (tendsto_unfoldedPoisson_fullRange hLap hδ hδ' hW hL hz h)

end NHBandPoisson
