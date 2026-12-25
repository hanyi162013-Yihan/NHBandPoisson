module

public import NHBandPoisson.PoissonPotentialSlope

/-! Only the logarithmic prefactor estimate remains in the translation
argument for both signs in (4.4). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def ProbePrefactorSlope (k : ℕ) (r j : Fin (n+1)) (q p C : ℝ) (y : Fin n → ℝ) : Prop :=
  let W := (k:ℝ)+2
  let x := probeRatioShift r j W q p
  let τ := (openBlockDistance r j:ℝ) / probeRatioScale W q
  ∃ g : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q (y+s • x))) (g t) t ∧
      |g t - p*τ/2| ≤ |p| * τ/32+C

/-- The prefactor part of Step 3, after integrating the omitted share.
The derivative includes the factor p/(Wα) in the displacement. -/
def PoissonRatioPrefactorBound : Prop :=
  ∀ δ : ℝ,0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ,
    ∀ k n : ℕ, W₀ ≤ k+2 → k+2 ≤ n+1 → n+1 ≤ (k+2)^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
    ∀ u ∈ Icc (0:ℝ) 1, ∀ y, ProbeScoreSmall (k+2) r q u y →
      ProbePrefactorSlope k r j q (1/2) C y ∧
      (openBlockDistance r j ≤ k+2 → ProbePrefactorSlope k r j q (-1/2) C y)

theorem probeRatioSlopes_of_prefactor (k : ℕ) (r j : Fin (n+1)) {q p C D : ℝ}
    {y : Fin n → ℝ} (hC : C ≤ D)
    (he : ProbePotentialSlope r j ((k:ℝ)+2) q p D y)
    (hp : ProbePrefactorSlope k r j q p C y) : ProbeRatioSlopes k r j q p D y := by
  obtain ⟨g,hg⟩ := hp
  exact ⟨he,g,fun t ht ↦ ⟨(hg t ht).1,(hg t ht).2.trans (add_le_add le_rfl hC)⟩⟩

theorem poissonRatioDirectional_of_prefactor (h : PoissonRatioPrefactorBound) :
    PoissonRatioDirectionalBounds := by
  intro δ hδ hδ'
  obtain ⟨C,hC,N,hN⟩ := h δ hδ hδ'
  obtain ⟨M,hM⟩ := eventually_probeIncrementScale δ
  let D := max C ((2/δ) * (probeEnergyBase δ + probeEnergyCube δ))
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D,hC.trans_le hCD,max M N,?_⟩
  intro k n hw hn hn' q hq r j u hu y hy
  obtain ⟨hW,he,hg,hg'⟩ := hM (k+2) (by omega)
  have hSlope (p : ℝ) (hp : |p|≤1) : ProbePotentialSlope r j ((k:ℝ)+2) q p D y := by
    have he' := probePotentialSlope_of_score hW (by omega : 0<n) hn' he hg hδ hq hp hu hg'
      (show (2/δ) * (probeEnergyBase δ + probeEnergyCube δ) ≤ D from le_max_right _ _) r j hy
    simpa only [Nat.cast_add,Nat.cast_ofNat] using he'
  obtain ⟨hf,hi⟩ := hN k n (by omega) hn hn' q hq r j u hu y hy
  exact ⟨probeRatioSlopes_of_prefactor k r j hCD (hSlope _ (by norm_num)) hf,
    fun hd ↦ probeRatioSlopes_of_prefactor k r j hCD (hSlope _ (by norm_num)) (hi hd)⟩

theorem poisson_path_ratios_of_prefactor (h : PoissonRatioPrefactorBound) :
    PoissonOpenRatioDecay ∧ PoissonOpenLocalInverseRatio :=
  poisson_path_ratios_of_directional (poissonRatioDirectional_of_prefactor h)

theorem poisson_lemma7_1_of_prefactor (h : PoissonRatioPrefactorBound) :
    PoissonOpenDerivativeMean ∧ PoissonOpenDerivativeTail :=
  poisson_lemma7_1_of_directional (poissonRatioDirectional_of_prefactor h)

end NHBandPoisson

