module

public import NHBandPoisson.UnfoldedRingTestMeanError
public import NHBandPoisson.PoissonPathErrors
public import NHBandPoisson.PoissonLimitConditional

/-! A finite-size Poisson error for compactly supported Lipschitz tests.
The same disk comparison controls both the Laplace functional and the
linearized expected intensity. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped NNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem abs_ringSpectralLaplace_sub_poisson_le_of_diskComparison
    {δ c C D : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) (hHits : OpenDiskMultipleHitBound δ D M)
    {W L : ℕ} (hW : 0<W) (hL : 0<L) (P : OpenPathPartition L)
    {k : ℕ} (hM : M≤k) (hk : 0<k) (hP : P.minimumLength k)
    (hSizes : ∀ l : P.Leaf,P.leafLength l≤2*k)
    (z : ℂ) (hν : c≤bulkMeanDensityLimit W z)
    {f : ℂ→ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hfCpt : HasCompactSupport f)
    (hf₀ : ∀ w,0≤f w) {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (hSupp : ∀ w,f w≠0 → ‖w‖<R) {m Δ η : ℝ}
    (hρ : ∀ w∈ball (0:ℂ) R,|unfoldedRingDensity W L z w-1|≤η) :
    let N : ℝ := ((W*L:ℕ):ℝ)
    let s := Real.sqrt (N*bulkMeanDensityLimit W z)
    let q := (W:ℝ)*(k:ℝ)/N
    let area := Real.pi*R^2/c
    let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*N)))
    let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
    let Y (A : BandMatrix W L) := P.unfoldedRingLeafEigenvalues s z A
    let g (w : ℂ) := 1-Real.exp (-f w)
    ball z (R/s)⊆bulk (δ/2) →
    (∫ A,configurationDiskCount (X A) 0 (R+r)+configurationDiskCount (Y A) 0 (R+r) ∂matrixLaw W L)≤m →
    (∀ w : ℂ,‖w‖≤R →
      (∫ A,|configurationDiskCount (X A) w r-configurationDiskCount (Y A) w r|
        ∂matrixLaw W L)≤Δ) →
    |ringSpectralLaplace bulkMeanDensityLimit W L z f-unitPlanarPoissonLaplace f|≤
      2*((K:ℝ)*r)*m+(Real.pi*r^2)⁻¹*(((∫ w,f w)+(∫ w,g w))*Δ)+
        2*(C*area)^2*q+D*area*χ+η*(∫ w,g w) := by
  intro N s q area χ X Y g hBall hMass hDiff
  let μ := matrixLaw W L
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hν₀ : 0<bulkMeanDensityLimit W z := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN hν₀)
  have hsN : c*N≤s^2 := by
    have he : s^2=N*bulkMeanDensityLimit W z := Real.sq_sqrt (mul_nonneg hN.le hν₀.le)
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN.le
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := P.measurable_unfoldedRingLeafEigenvalues s z
  have hF (w : ℂ) (hw : R<‖w‖) : f w=0 := by
    by_contra hn
    exact (hSupp w hn).not_ge hw.le
  have hg : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun a b ↦ by
    have he : g a-g b=-(Real.exp (-f a)-Real.exp (-f b)) := by unfold g; ring
    rw [Real.dist_eq,he,abs_neg]
    exact (abs_exp_neg_sub_exp_neg_le (hf₀ a) (hf₀ b)).trans
      ((Real.dist_eq _ _).symm ▸ hf.dist_le_mul a b)
  have hg₀ (w : ℂ) : 0≤g w :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ w)))
  have hg₁ (w : ℂ) : g w≤1 := sub_le_self _ (Real.exp_nonneg _)
  have hgSupp (w : ℂ) (hw : g w≠0) : f w≠0 := by
    intro hn
    exact hw (by simp [g,hn])
  have hgCpt : HasCompactSupport g :=
    hfCpt.of_isClosed_subset isClosed_closure (closure_mono (fun w hw ↦
      Function.mem_support.mpr (hgSupp w (Function.mem_support.mp hw))))
  have hEps : 0≤(K:ℝ)*r := mul_nonneg K.coe_nonneg hr.le
  let Λ := ∫ w,g w
  let E := (K:ℝ)*r*m
  let t := (Real.pi*r^2)⁻¹
  let F := ∫ w,f w
  let Rf := ∫ A,Real.exp (-(∑ j,f (X A j))) ∂μ
  let Yf := ∫ A,Real.exp (-(∑ j,f (Y A j))) ∂μ
  let Rg := ∫ A,∑ j,g (X A j) ∂μ
  let Yg := ∫ A,∑ j,g (Y A j) ∂μ
  have hLap : |Rf-Yf|≤E+t*(F*Δ) := by
    have h := abs_configurationLaplace_sub_le_of_diskComparison μ hX hY hf.continuous hfCpt hf₀ hr hEps
      hF (abs_diskSmoothedTest_sub_le_of_lipschitz hf hfCpt hr) hMass (fun w hw ↦ hDiff w (hSupp w hw).le)
    simp_rw [abs_of_nonneg (hf₀ _)] at h
    exact h
  have hLinear : |Rg-Yg|≤E+t*(Λ*Δ) := by
    have h := abs_configurationTest_sub_le_of_diskComparison μ hX hY hg.continuous hgCpt hg₀ hg₁ hr hEps
      (fun w hw ↦ by simp [g,hF w hw]) (abs_diskSmoothedTest_sub_le_of_lipschitz hg hgCpt hr)
      hMass (fun w hw ↦ hDiff w (hSupp w (hgSupp w hw)).le)
    simp_rw [abs_of_nonneg (hg₀ _)] at h
    exact h
  have hRate : |Rg-Λ|≤η*Λ :=
    abs_integral_unfoldedRingTest_sub_volume_le hW hL z hν₀ hg.continuous hgCpt hg₀ hg₁
      (fun w hw ↦ hρ w (by simpa only [mem_ball,dist_zero_right] using hSupp w (hgSupp w hw)))
  let μp (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
  let a (l : P.Leaf) (A : BandMatrix W (P.leafLength l)) :=
    fun j ↦ f ((s:ℂ)*(orderedEigenvalues A j-z))
  have ha (l : P.Leaf) : Measurable (a l) :=
    measurable_pi_iff.mpr fun j ↦ hf.continuous.measurable.comp
      (((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul (s:ℂ))
  have hCell := independentBoxLaplace_error μp a ha (fun _ _ _ ↦ hf₀ _) (Λ:=Λ) (integral_nonneg hg₀)
  have hProd : Yf=∫ x,Real.exp (-(∑ l,∑ j,a l (x l) j)) ∂Measure.pi μp :=
    P.integral_unfoldedRingLeafLaplace_eq_product s z hf.continuous.measurable
  have hSum : (∑ l,expectedBoxLinearized μp a l)=Yg :=
    P.sum_expectedBoxLinearized_eq_integral_unfoldedRingLeafTest s z hf.continuous.measurable hf₀
  rw [← hProd,hSum] at hCell
  have hE₁ (l : P.Leaf) :=
    P.expectedBoxLoss_and_multipleHit_le_disk (W:=W) l hs z R hf.continuous.measurable hf₀ hSupp
  obtain ⟨hSq,hMulti⟩ := poisson_pathDiskMoments_le hc hC hD hOpen hHits hW hL P
    hM hk hP hSizes hs hsN hR hBall
  have hLoss : (∑ l,expectedBoxLoss μp a l ^ 2)≤2*(C*area)^2*q :=
    (Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀
      (expectedBoxLoss_nonneg μp a l (fun _ _ ↦ hf₀ _)) (hE₁ l).1 2).trans hSq
  have hHitsSum : (∑ l,expectedBoxMultipleHit μp a l)≤D*area*χ :=
    (Finset.sum_le_sum fun l _ ↦ (hE₁ l).2).trans hMulti
  rw [mul_assoc (2:ℝ) ((K:ℝ)*r) m]
  change |Rf-Real.exp (-Λ)|≤2*E+t*((F+Λ)*Δ)+2*(C*area)^2*q+D*area*χ+η*Λ
  have hCutMean := abs_sub_le Yg Rg Λ
  rw [abs_sub_comm Yg Rg] at hCutMean
  have hFinal := abs_sub_le Rf Yf (Real.exp (-Λ))
  rw [add_mul,mul_add]
  linarith only [hLap,hLinear,hRate,hCell,hLoss,hHitsSum,hCutMean,hFinal]

end NHBandPoisson
