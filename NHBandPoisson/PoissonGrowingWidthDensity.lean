module

public import NHBandPoisson.BulkMeanDensityLimit
public import NHBandPoisson.ProportionalBandPoissonLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The v64 bulk density estimate and the change from the density-unfolded
Poisson limit to the square-root scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

/-- The density estimate in the growing-width clause of Theorem 1.4. -/
def GrowingWidthBulkDensityRate (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∃ C>0, ∀ᶠ W : ℕ in atTop,
    ∀ z∈bulk δ, |Real.pi*ν W z-1|≤C*(W:ℝ)^(-(1/200:ℝ))

theorem tendstoUniformlyOn_bulkDensity_of_growingWidthRate {ν : ℕ → ℂ → ℝ}
    (h : GrowingWidthBulkDensityRate ν) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    TendstoUniformlyOn ν (fun _ ↦ Real.pi⁻¹) atTop (bulk δ) := by
  obtain ⟨C,hC,hRate⟩ := h δ hδ hδ'
  have hPow : Tendsto (fun W : ℕ ↦ (W:ℝ)^(-(1/200:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/200)).comp tendsto_natCast_atTop_atTop
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hCε : 0<Real.pi*ε := mul_pos Real.pi_pos hε
  filter_upwards [hRate,(by simpa only [mul_zero] using hPow.const_mul C :
    Tendsto (fun W : ℕ ↦ C*(W:ℝ)^(-(1/200:ℝ))) atTop (𝓝 0)).eventually
      (gt_mem_nhds hCε)] with W hW hSmall z hz
  rw [dist_comm,Real.dist_eq]
  apply (lt_of_mul_lt_mul_left ?_ Real.pi_pos.le)
  have hEq : Real.pi*(ν W z-Real.pi⁻¹)=Real.pi*ν W z-1 := by
    rw [mul_sub,mul_inv_cancel₀ Real.pi_pos.ne']
  calc
    Real.pi*|ν W z-Real.pi⁻¹| = |Real.pi*(ν W z-Real.pi⁻¹)| := by
      rw [abs_mul,abs_of_pos Real.pi_pos]
    _ < Real.pi*ε := by rw [hEq]; exact (hW z hz).trans_lt hSmall

theorem tendsto_bulkDensity_of_growingWidthRate {ν : ℕ → ℂ → ℝ}
    (h : GrowingWidthBulkDensityRate ν) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {W : ℕ → ℕ} {z : ℕ → ℂ} (hW : Tendsto W atTop atTop) (hz : ∀ n, z n∈bulk δ) :
    Tendsto (fun n ↦ ν (W n) (z n)) atTop (𝓝 Real.pi⁻¹) := by
  have hU := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_bulkDensity_of_growingWidthRate h hδ hδ')
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hW.eventually (hU ε hε)] with n hn
  simpa only [dist_comm] using hn (z n) (hz n)

/-- The planar Poisson law with intensity `1 / π` in ordinary planar area. -/
def piInversePlanarPoissonLaw : ProbabilityMeasure PlanarVagueMeasure :=
  proportionalPlanarPoissonLaw ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩

theorem integral_piInversePlanarPoissonLaw_laplace (f : PlanarLaplaceTest) :
    (∫ x,(PlanarVagueMeasure.laplace x f:ℝ) ∂piInversePlanarPoissonLaw)=
      Real.exp (-(Real.pi⁻¹*(∫ z,1-Real.exp (-f.val z)))) :=
  integral_proportionalPlanarPoissonLaw_laplace _ f

theorem tendsto_sqrtSizeSpectrum_of_density_limit
    {W L : ℕ → ℕ}
    (μ : ∀ n : ℕ, Measure (BandMatrix (W n) (L n))) [∀ n,IsProbabilityMeasure (μ n)]
    (ν : ℕ → ℝ) (z : ℕ → ℂ) (hν : Tendsto ν atTop (𝓝 Real.pi⁻¹))
    (hOwn : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν n)) (z n)) atTop (𝓝 unitPlanarPoissonLaw)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n)
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n)) atTop (𝓝 piInversePlanarPoissonLaw) := by
  let p : Ioi (0:ℝ) := ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩
  change Tendsto ν atTop (𝓝 (p:ℝ)) at hν
  let d (n : ℕ) : Ioi (0:ℝ) := ⟨max (ν n) ((p:ℝ)/2),lt_of_lt_of_le (by positivity) (le_max_right _ _)⟩
  have hd : Tendsto d atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n ↦ max (ν n) ((p:ℝ)/2)) atTop (𝓝 (p:ℝ))
    have hp : (p:ℝ)/2≤p := by have hh : 0<(p:ℝ) := p.property; linarith
    simpa only [max_eq_left hp] using hν.max (tendsto_const_nhds (x:=(p:ℝ)/2))
  have hD := continuous_inverseSqrtScale.continuousAt.tendsto.comp hd
  have hHalf : (p:ℝ)/2<(p:ℝ) := by have hh : 0<(p:ℝ) := p.property; linarith
  have hPos : ∀ᶠ n in atTop, (p:ℝ)/2<ν n := hν.eventually (lt_mem_nhds hHalf)
  refine (tendsto_dilatedPlanarLaw hD hOwn).congr' ?_
  filter_upwards [hPos] with n hn
  rw [dilatedPlanarLaw_scaledBandSpectralPointProcessLaw]
  have hE : (d n:ℝ)=ν n := max_eq_left hn.le
  have hV : 0<ν n := hE ▸ (d n).property
  change scaledBandSpectralPointProcessLaw (μ n)
    ((Real.sqrt (d n:ℝ))⁻¹*Real.sqrt (((W n*L n:ℕ):ℝ)*ν n)) (z n)=_
  rw [hE,mul_comm (((W n*L n:ℕ):ℝ)),Real.sqrt_mul hV.le,← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hV).ne',one_mul]

theorem tendsto_ringPoisson_sqrtSize_of_growingWidthRate {ν : ℕ → ℂ → ℝ}
    (hDensity : GrowingWidthBulkDensityRate ν) (hPoisson : BulkPoissonPointProcessLimit ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (z : ℕ → ℂ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hz : ∀ n,z n∈bulk δ)
    (hGrow : Tendsto W atTop atTop) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  tendsto_sqrtSizeSpectrum_of_density_limit (fun n ↦ matrixLaw (W n) (L n)) (fun n ↦ ν (W n) (z n)) z
    (tendsto_bulkDensity_of_growingWidthRate hDensity hδ hδ' hGrow hz)
    (hPoisson δ hδ hδ' W L z hW hL hz hN hScale)

end NHBandPoisson
