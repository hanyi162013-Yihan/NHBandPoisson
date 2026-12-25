module

public import NHBandPoisson.PoissonCutSequence
public import NHBandPoisson.PoissonPathErrors
public import NHBandPoisson.PoissonUnfoldedRingMeanLimit
public import NHBandPoisson.UnfoldedLeafLinearized

/-! Assemble the uniform Laplace limit from the density bounds and the
ordinary path multiple-hit estimate. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace NHBandPoisson

/-- The reference ring upper bound of Proposition 5.1. -/
def ReferenceRingDensityUpper (δ C B : ℝ) : Prop :=
  ∀ W L : ℕ, 0<W → 6≤L → B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
    ∀ z∈bulk (δ/2), (finiteRingDensity W L z).toReal≤C

private theorem tendsto_of_abs_sub_zero {a b : ℕ → ℝ} {x : ℝ}
    (hb : Tendsto b atTop (𝓝 x))
    (hab : Tendsto (fun n ↦ |a n-b n|) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 x) := by
  have h : Tendsto (fun n ↦ a n-b n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,sub_zero] using hab
  simpa only [sub_add_cancel,zero_add] using h.add hb

set_option maxHeartbeats 1600000 in
theorem poisson_ringSpectralLaplace_tendsto_of_density_and_multipleHits
    {δ c C D B : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hc : 0<c) (hC : 0≤C) (hD : 0≤D) (hB : 0≤B)
    (hLower : ∀ W : ℕ, 0<W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (hUpper : ReferenceRingDensityUpper δ C B) {M : ℕ}
    (hOpen : OpenBulkDensityUpper δ C M) (hMultiple : OpenDiskMultipleHitBound δ D M)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hZ : ∀ n, z n∈bulk δ)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {f : ℂ → ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f) (hf₀ : ∀ w, 0≤f w) :
    Tendsto (fun n ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) (z n) f)
      atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
  classical
  let ν (n : ℕ) := bulkMeanDensityLimit (W n) (z n)
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν n)
  have hW₀ (n : ℕ) : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ (n : ℕ) : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hν (n : ℕ) : c≤ν n := hLower (W n) (hW₀ n) (z n) (hZ n)
  obtain ⟨hS,hS_top,_⟩ := poisson_unfoldingScale hc W L ν hW hL hν hN h
  have hSN (n : ℕ) : c*((W n*L n:ℕ):ℝ)≤s n^2 := by
    have hNr : 0≤((W n*L n:ℕ):ℝ) := Nat.cast_nonneg _
    dsimp [s]
    rw [Real.sq_sqrt (mul_nonneg hNr (hc.le.trans (hν n))),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν n) hNr
  obtain ⟨P,hSizes,hMass,hDiff⟩ :=
    exists_poissonPartition_diskControl hδ hδ' hc hC M hOpen W L z ν hZ hν hW hL hN h
  let μ (n : ℕ) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX (n : ℕ) : Measurable (X n) := measurable_unfoldedRingEigenvalues (s n) (z n)
  have hY (n : ℕ) : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues (s n) (z n)
  let g (w : ℂ) := 1-Real.exp (-f w)
  have hg : Continuous g := continuous_const.sub (Real.continuous_exp.comp hf.neg)
  have hg₀ (w : ℂ) : 0≤g w := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ w)))
  have hg₁ (w : ℂ) : g w≤1 := sub_le_self _ (Real.exp_nonneg _)
  have hgCpt : HasCompactSupport g := by
    refine hCpt.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro w hw
    apply Function.mem_support.mpr
    intro hz
    exact (Function.mem_support.mp hw) (by simp [g,hz])
  let Λ := ∫ w : ℂ, g w
  have hΛ : 0≤Λ := integral_nonneg hg₀
  have hLinearX : Tendsto (fun n ↦ ∫ A, ∑ j, g (X n A j) ∂μ n) atTop (𝓝 Λ) :=
    poisson_unfoldedRingTest_tendsto hδ hδ' hc hC hB hLower hUpper W L z hZ hW hL hN h hg hgCpt hg₀ hg₁
  have hLinearDiff := tendsto_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    hg hgCpt hg₀ id (fun _ _ _ _ ↦ le_rfl)
    (fun n ↦ integrable_configurationTest_sum (μ n) (hX n) hg.measurable hg₀ hg₁)
    (fun n ↦ integrable_configurationTest_sum (μ n) (hY n) hg.measurable hg₀ hg₁)
  have hLinearY : Tendsto (fun n ↦ ∫ A, ∑ j, g (Y n A j) ∂μ n) atTop (𝓝 Λ) :=
    tendsto_of_abs_sub_zero hLinearX (by simpa only [id,abs_sub_comm] using hLinearDiff)
  let μp (n : ℕ) (i : (P n).Leaf) := openMatrixLaw (W n) ((P n).leafLength i)
  let a (n : ℕ) (i : (P n).Leaf) (A : BandMatrix (W n) ((P n).leafLength i)) :=
    fun j ↦ f ((s n:ℂ)*(orderedEigenvalues A j-z n))
  have ha (n : ℕ) (i : (P n).Leaf) : Measurable (a n i) := by
    apply measurable_pi_iff.mpr
    intro j
    exact hf.measurable.comp (((measurable_orderedEigenvalues.eval (a := j)).sub_const (z n)).const_mul _)
  have ha₀ (n : ℕ) (i : (P n).Leaf) (A : BandMatrix (W n) ((P n).leafLength i))
      (j : Fin (Fintype.card (Site (W n) ((P n).leafLength i)))) : 0≤a n i A j := hf₀ _
  have hLinear : Tendsto (fun n ↦ ∑ i, expectedBoxLinearized (μp n) (a n) i) atTop (𝓝 Λ) := by
    convert hLinearY using 1
    ext n
    exact (P n).sum_expectedBoxLinearized_eq_integral_unfoldedRingLeafTest (s n) (z n) hf.measurable hf₀
  obtain ⟨R,hR,hSupport⟩ := hCpt.isBounded.subset_ball_lt 0 (0:ℂ)
  have hSupp (w : ℂ) (hw : f w≠0) : ‖w‖<R := by
    simpa only [mem_ball,dist_zero_right] using hSupport (subset_tsupport _ (Function.mem_support.mpr hw))
  obtain ⟨hSq,hHits⟩ := poisson_pathErrors_tendsto hδ hδ' hc hC hD hOpen hMultiple
    W L z s P hZ hS hS_top hSN hW₀ hL₀ hN h hSizes hf.measurable hf₀ hR hSupp hLinear
  have hProduct := independentBoxLaplace_tendsto atTop μp a ha ha₀ hΛ hSq hHits hLinear
  have hLaplaceY : Tendsto (fun n ↦ ∫ A, Real.exp (-(∑ j, f (Y n A j))) ∂μ n) atTop
      (𝓝 (Real.exp (-Λ))) := by
    convert hProduct using 1
    ext n
    exact (P n).integral_unfoldedRingLeafLaplace_eq_product (s n) (z n) hf.measurable
  have hLaplaceDiff := tendsto_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    hf hCpt hf₀ (fun a ↦ Real.exp (-a)) (fun _ _ ha hb ↦ abs_exp_neg_sub_exp_neg_le ha hb)
    (fun n ↦ integrable_configurationLaplace (μ n) (hX n) hf.measurable hf₀)
    (fun n ↦ integrable_configurationLaplace (μ n) (hY n) hf.measurable hf₀)
  exact tendsto_of_abs_sub_zero hLaplaceY hLaplaceDiff

/-- The uniform Laplace conclusion of Theorem 1.4 at each bulk margin,
under the upper density estimates and the ordinary path disk estimate. -/
theorem poisson_ringSpectralLaplace_tendstoUniformlyOn_of_density_and_multipleHits
    {δ c C D B : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hc : 0<c) (hC : 0≤C) (hD : 0≤D) (hB : 0≤B)
    (hLower : ∀ W : ℕ, 0<W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (hUpper : ReferenceRingDensityUpper δ C B) {M : ℕ}
    (hOpen : OpenBulkDensityUpper δ C M) (hMultiple : OpenDiskMultipleHitBound δ D M)
    (W L : ℕ → ℕ) (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {f : ℂ → ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f) (hf₀ : ∀ w, 0≤f w) :
    TendstoUniformlyOn (fun n w ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) w f)
      (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ) := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let Q (n : ℕ) (w : ℂ) :=
    ε≤dist (unitPlanarPoissonLaplace f) (ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) w f)
  let z (n : ℕ) : ℂ := if hn : ∃ w∈bulk δ, Q n w then hn.choose else 0
  have hz₀ : (0:ℂ)∈bulk δ := by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using (sub_nonneg.mpr hδ'.le : (0:ℝ)≤1-δ)
  have hz (n : ℕ) : z n∈bulk δ := by
    unfold z
    split_ifs with he
    · exact he.choose_spec.1
    · exact hz₀
  have hZ := poisson_ringSpectralLaplace_tendsto_of_density_and_multipleHits hδ hδ'
    hc hC hD hB hLower hUpper hOpen hMultiple W L z hz hW hL hN h hf hCpt hf₀
  filter_upwards [(Metric.tendsto_nhds.mp hZ) ε hε] with n hn w hw
  by_contra! hFail
  have hAll : ∃ w∈bulk δ, Q n w := ⟨w,hw,hFail⟩
  have hBad : Q n (z n) := by
    unfold z
    rw [dif_pos hAll]
    exact hAll.choose_spec.2
  apply not_lt_of_ge hBad
  rw [dist_comm]
  exact hn

/-- The statement of Theorem 1.4 follows once the bulk lower bound,
the two upper density bounds, and the ordinary path disk estimate hold. -/
theorem theorem1_4_of_density_and_multipleHits
    (hLower : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ c>0, ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (hEstimates : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ C≥0, ∃ B≥0, ∃ D≥0, ∃ M : ℕ,
        ReferenceRingDensityUpper δ C B ∧ OpenBulkDensityUpper δ C M ∧
          OpenDiskMultipleHitBound δ D M) :
    Theorem1_4 := by
  refine ⟨bulkMeanDensityLimit,isBulkMeanDensity_bulkMeanDensityLimit,?_⟩
  intro δ hδ hδ'
  obtain ⟨c,hc,hcLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,hOpen,hHits⟩ := hEstimates δ hδ hδ'
  refine ⟨⟨c,hc,hcLower⟩,?_⟩
  intro W L hW hL hN h f hf hCpt hf₀
  exact poisson_ringSpectralLaplace_tendstoUniformlyOn_of_density_and_multipleHits hδ hδ'
    hc hC hD hB (fun W hW ↦ hcLower W (Nat.succ_le_iff.mpr hW))
    hUpper hOpen hHits W L hW hL hN h hf hCpt hf₀

end NHBandPoisson
