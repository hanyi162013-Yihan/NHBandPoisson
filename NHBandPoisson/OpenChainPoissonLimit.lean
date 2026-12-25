module

public import NHBandPoisson.SingleCutDiskLimit
public import NHBandPoisson.PoissonPointProcessLimit

/-! The Poisson limit transfers to the ordinary open matrix using
the original coupling that deletes the two wraparound blocks. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace NHBandPoisson

noncomputable section

/-- The open-chain Laplace functional using the same periodic density for unfolding. -/
def openSpectralLaplace (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ) (f : ℂ → ℝ) : ℝ :=
  ∫ A,Real.exp (-(∑ j,f ((Real.sqrt (((W*L:ℕ):ℝ)*ν W z):ℂ)*(orderedEigenvalues A j-z))))
    ∂openMatrixLaw W L

def openSpectralPointProcessLaw (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ) :
    ProbabilityMeasure PlanarVagueMeasure :=
  scaledBandSpectralPointProcessLaw (openMatrixLaw W L) (Real.sqrt (((W*L:ℕ):ℝ)*ν W z)) z

theorem integral_openSpectralPointProcessLaw_laplace (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ)
    (f : PlanarLaplaceTest) :
    (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂openSpectralPointProcessLaw ν W L z)=
      openSpectralLaplace ν W L z f.val :=
  integral_scaledBandSpectralPointProcessLaw_laplace _ _ _ f

set_option maxHeartbeats 1500000 in
theorem tendsto_abs_ringSpectralLaplace_sub_open_zero
    {ν : ℕ → ℂ → ℝ} {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hZ : ∀ n,z n∈bulk δ)
    (hν : ∀ n,c≤ν (W n) (z n))
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {f : ℂ → ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f) (hf₀ : ∀ w,0≤f w) :
    Tendsto (fun n ↦ |ringSpectralLaplace ν (W n) (L n) (z n) f -
      openSpectralLaplace ν (W n) (L n) (z n) f|) atTop (𝓝 0) := by
  let N (n : ℕ) : ℝ := (W n*L n:ℕ)
  let s (n : ℕ) := Real.sqrt (N n*ν (W n) (z n))
  let μ (n : ℕ) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Z (n : ℕ) (A : BandMatrix (W n) (L n)) := cutPeriodicWrap A
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := X n (Z n A)
  have hMP (n : ℕ) : MeasurePreserving (Z n) (μ n) (openMatrixLaw (W n) (L n)) :=
    measurePreserving_cutPeriodicWrap (W n) (L n)
  have hX (n : ℕ) : Measurable (X n) := measurable_unfoldedRingEigenvalues (s n) (z n)
  have hY (n : ℕ) : Measurable (Y n) := (hX n).comp (hMP n).measurable
  have hW₀ (n : ℕ) : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ (n : ℕ) : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hNr (n : ℕ) : 0<N n := by
    change 0<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)
  obtain ⟨hs,hsTop,_⟩ := poisson_unfoldingScale hc W L (fun n ↦ ν (W n) (z n)) hW hL hν hN hScale
  have hSN (n : ℕ) : c*N n≤(s n)^2 := by
    change c*N n≤Real.sqrt (N n*ν (W n) (z n))^2
    rw [Real.sq_sqrt (mul_nonneg (hNr n).le (hc.le.trans (hν n))),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν n) (hNr n).le
  have hS := singleCutBandwidthScale_of_poisson hN hScale
  obtain ⟨C,hC,b,hb,τ,hτ,hGap⟩ :=
    exists_singleCut_diskControl hδ hδ' (D:=1) zero_le_one hc W L s hs hSN hsTop hW hL hN hS
  have hDiff : ∀ R>0, ∀ r>0, ∀ ε>0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
      (∫ A,|configurationDiskCount (X n A) u r-configurationDiskCount (Y n A) u r| ∂μ n)≤ε := by
    intro R hR r hr ε hε
    have hInv : Tendsto (fun n ↦ (N n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have hRate := (hτ.const_mul (C*r^2)).add (hInv.const_mul b)
    simp only [mul_zero,add_zero] at hRate
    filter_upwards [hGap (max R r) (hR.trans_le (le_max_left _ _)),
      (tendsto_order.mp hRate).2 ε hε] with n hn hRte u hu
    have hCut := hn (z n) (hZ n) u (hu.trans (le_max_left _ _)) r hr.le (le_max_right _ _)
    simp only [ringOpenCountGap] at hCut
    change (∫ A : BandMatrix (W n) (L n), |configurationDiskCount (X n A) u r-
      configurationDiskCount (Y n A) u r| ∂μ n)≤ε
    have hEq (A : BandMatrix (W n) (L n)) :
        configurationDiskCount (X n A) u r=
          (eigenvalueCountIn A (ball (z n+u/(s n:ℂ)) (r/s n)):ℝ) :=
      configurationDiskCount_unfolded_eq_eigenvalueCountIn A (hs n) (z n) u r
    simp_rw [hEq,fun A : BandMatrix (W n) (L n) ↦ show
      configurationDiskCount (Y n A) u r=
        (eigenvalueCountIn (Z n A) (ball (z n+u/(s n:ℂ)) (r/s n)):ℝ) from hEq (Z n A)]
    rw [Real.rpow_neg_one] at hCut
    exact hCut.trans hRte.le
  have hLTop : Tendsto L atTop atTop := by
    obtain ⟨hCollarTop,_,hCollar⟩ := poissonCollarBlocks_singleCut_scale
      (a:=1) zero_lt_one W L hW hL hN hS
    apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [hCollarTop.eventually_ge_atTop M,hCollar] with n h₁ h₂
    omega
  obtain ⟨A,hA,B,hB,D,hD,M,_,hOpen,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  have hMass : ∀ R>0, ∃ M≥0, ∀ᶠ n in atTop,
      (∫ A,configurationDiskCount (X n A) 0 R+configurationDiskCount (Y n A) 0 R ∂μ n)≤M := by
    intro R hR
    let T := A*Real.pi*R^2/c
    refine ⟨1+2*T,by unfold T; positivity,?_⟩
    filter_upwards [hLTop.eventually_ge_atTop M,hDiff R hR R hR 1 zero_lt_one,
      hsTop.eventually_ge_atTop (8*R/δ)] with n hLn hError hsBig
    have hContain : (‖(0:ℂ)‖+R)/s n≤δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ (hs n)).mpr
      have hBig := (div_le_iff₀ hδ).mp hsBig
      linarith
    have hBulk := unfolded_closedBall_subset_bulk hδ hδ'.le (hs n) (hZ n) hContain
    let Xc (P : BandMatrix (W n) (L n)) := configurationDiskCount (X n P) 0 R
    let Yc (P : BandMatrix (W n) (L n)) := configurationDiskCount (Y n P) 0 R
    have hXc : Measurable Xc := measurable_configurationDiskCount _ (hX n) 0 R
    have hY' : (∫ P,Yc P ∂μ n)≤T := by
      have hm : (∫ P,Yc P ∂μ n)=∫ P,Xc P ∂openMatrixLaw (W n) (L n) := by
        rw [← (hMP n).map_eq,integral_map (hMP n).measurable.aemeasurable hXc.aestronglyMeasurable]
      rw [hm]
      have hBound := integral_openUnfoldedDiskCount_le_density (hW₀ n) (hL₀ n) (hs n) hA
        (z n) 0 hR.le (fun w hw ↦ hOpen _ _ (hW₀ n) hLn w (hBulk (ball_subset_closedBall hw)))
      have hScale' : (R/s n)^2≤R^2/(c*N n) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc (hNr n)) (hSN n)
      refine hBound.trans ?_
      change N n*A*(Real.pi*(R/s n)^2)≤T
      calc
        _≤N n*A*(Real.pi*(R^2/(c*N n))) := by gcongr
        _=_ := by unfold T; field_simp [hc.ne',(hNr n).ne']
    have hXi : Integrable Xc (μ n) := integrable_configurationDiskCount _ (hX n) 0 R
    have hYi : Integrable Yc (μ n) := integrable_configurationDiskCount _ (hY n) 0 R
    have hErr : (∫ P,|Xc P-Yc P| ∂μ n)≤1 := hError 0 (by simpa using hR.le)
    have hAbs : Integrable (fun P ↦ |Xc P-Yc P|) (μ n) := (hXi.sub hYi).abs
    have hY₂ := hYi.const_mul 2
    change (∫ P,Xc P+Yc P ∂μ n)≤_
    calc
      _≤∫ P,|Xc P-Yc P|+2*Yc P ∂μ n := integral_mono (hXi.add hYi) (hAbs.add hY₂)
        (fun P ↦ by change Xc P+Yc P≤|Xc P-Yc P|+2*Yc P; linarith [le_abs_self (Xc P-Yc P)])
      _=(∫ P,|Xc P-Yc P| ∂μ n)+2*(∫ P,Yc P ∂μ n) := by
        rw [integral_add hAbs hY₂,integral_const_mul]
      _≤_ := add_le_add hErr (mul_le_mul_of_nonneg_left hY' (by norm_num))
  have hComp := tendsto_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    hf hCpt hf₀ (fun a ↦ Real.exp (-a)) (fun _ _ ha hb ↦ abs_exp_neg_sub_exp_neg_le ha hb)
    (fun n ↦ integrable_configurationLaplace (μ n) (hX n) hf.measurable hf₀)
    (fun n ↦ integrable_configurationLaplace (μ n) (hY n) hf.measurable hf₀)
  have hEq (n : ℕ) :
      (∫ P,Real.exp (-(∑ j,f (Y n P j))) ∂μ n)=openSpectralLaplace ν (W n) (L n) (z n) f := by
    let g (P : BandMatrix (W n) (L n)) := Real.exp (-(∑ j,f (X n P j)))
    have hgi : Integrable g (openMatrixLaw (W n) (L n)) :=
      integrable_configurationLaplace _ (hX n) hf.measurable hf₀
    change (∫ P,g (Z n P) ∂μ n)=∫ P,g P ∂openMatrixLaw (W n) (L n)
    rw [← (hMP n).map_eq,integral_map (hMP n).measurable.aemeasurable]
    exact (hMP n).map_eq ▸ hgi.aestronglyMeasurable
  simp_rw [hEq] at hComp
  exact hComp

private theorem tendstoUniformlyOn_const_of_all_centers {A : ℕ → ℂ → ℝ} {u : ℝ} {K : Set ℂ}
    (hK : K.Nonempty)
    (h : ∀ z : ℕ → ℂ, (∀ n,z n∈K) → Tendsto (fun n ↦ A n (z n)) atTop (𝓝 u)) :
    TendstoUniformlyOn A (fun _ ↦ u) atTop K := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let Q (n : ℕ) (w : ℂ) := ε≤dist u (A n w)
  let z (n : ℕ) := if h : ∃ w∈K,Q n w then h.choose else hK.some
  have hz (n : ℕ) : z n∈K := by
    unfold z
    split_ifs with h
    · exact h.choose_spec.1
    · exact hK.some_mem
  filter_upwards [(Metric.tendsto_nhds.mp (h z hz)) ε hε] with n hn w hw
  by_contra! hw'
  have h' : ∃ w∈K,Q n w := ⟨w,hw,hw'⟩
  have hBad : ε≤dist u (A n (z n)) := by
    unfold z
    rw [dite_eq_left h']
    exact h'.choose_spec.2
  exact (not_lt_of_ge hBad) (by simpa only [dist_comm] using hn)

/-- Both Poisson limit conclusions for the ordinary open chain, with
unfolding by the same limiting density as for the periodic ensemble. -/
def OpenChainPoissonLimit (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ W L : ℕ → ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    (∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ w,0≤f w) →
      TendstoUniformlyOn (fun n w ↦ openSpectralLaplace ν (W n) (L n) w f)
        (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)) ∧
    ∀ z : ℕ → ℂ, (∀ n,z n∈bulk δ) →
      Tendsto (fun n ↦ openSpectralPointProcessLaw ν (W n) (L n) (z n))
        atTop (𝓝 unitPlanarPoissonLaw)

theorem openChainPoissonLimit_of_theorem1_4 (h : Theorem1_4) :
    ∃ ν : ℕ → ℂ → ℝ, IsBulkMeanDensity ν ∧ OpenChainPoissonLimit ν := by
  obtain ⟨ν,hν,h⟩ := h
  refine ⟨ν,hν,?_⟩
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨⟨c,hc,hcν⟩,hRing⟩ := h δ hδ hδ'
  have hK : (bulk δ).Nonempty := ⟨0,by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  have hSeq (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) (f : ℂ → ℝ)
      (hf : Continuous f) (hCpt : HasCompactSupport f) (hf₀ : ∀ w,0≤f w) :
      Tendsto (fun n ↦ openSpectralLaplace ν (W n) (L n) (z n) f)
        atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
    have hR : Tendsto (fun n ↦ ringSpectralLaplace ν (W n) (L n) (z n) f)
        atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hRing W L hW hL hN hScale f hf hCpt hf₀)) ε hε] with n hn
      simpa only [dist_comm] using hn (z n) (hz n)
    have hDiff := tendsto_abs_ringSpectralLaplace_sub_open_zero hδ hδ' hc W L z hz
      (fun n ↦ hcν (W n) (hW n) (z n) (hz n)) hW hL hN hScale hf hCpt hf₀
    have hSub : Tendsto (fun n ↦ ringSpectralLaplace ν (W n) (L n) (z n) f-
        openSpectralLaplace ν (W n) (L n) (z n) f) atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq,sub_zero] using hDiff
    simpa only [sub_sub_cancel,sub_zero] using hR.sub hSub
  constructor
  · exact fun f hf hCpt hf₀ ↦ tendstoUniformlyOn_const_of_all_centers hK
      (fun z hz ↦ hSeq z hz f hf hCpt hf₀)
  · intro z hz
    apply PlanarVagueMeasure.tendsto_of_laplace unitPlanarPoissonLaw_innerRegular
    intro f
    simp_rw [integral_openSpectralPointProcessLaw_laplace,integral_unitPlanarPoissonLaw_laplace]
    exact hSeq z hz f.val f.val.continuous f.val.hasCompactSupport f.property

end

end NHBandPoisson
