module

public import NHBandPoisson.SingleCutScale
public import NHBandPoisson.UnfoldedDiskCutComparison
public import NHBandPoisson.OpenShortPathSecondMoment

/-! Expected counts on the periodic ring and on the ordinary chain
are close under the coupling that deletes the wraparound blocks. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

noncomputable def ringOpenCountGap (W L : ℕ) (S : Set ℂ) : ℝ :=
  ∫ A : BandMatrix W L, |(eigenvalueCountIn A S:ℝ)-
    (eigenvalueCountIn (cutPeriodicWrap A) S:ℝ)| ∂matrixLaw W L

theorem ringOpenCountGap_nonneg (W L : ℕ) (S : Set ℂ) : 0≤ringOpenCountGap W L S :=
  integral_nonneg (fun _ ↦ abs_nonneg _)

theorem exists_singleCut_unfoldedDisk_comparison
    {δ D c C : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hc : 0<c) (hC : 0≤C) :
    ∃ a>0, ∃ b>0, ∀ {W L h : ℕ},
      4≤L → 0<W → 0<h → 2*h+2*h<L →
      a*(W:ℝ)*Real.log ((W*L:ℕ):ℝ)≤((h-1:ℕ):ℝ) →
      ∀ {s : ℝ}, 0<s → c*((W*L:ℕ):ℝ)≤s^2 →
      ∀ {z : ℂ}, z∈bulk δ → ∀ (u : ℂ) (r : ℝ), 0≤r → r/s≤1 → (‖u‖+r)/s≤δ/8 →
      (∀ w∈bulk (δ/2),finiteOpenDensity W (2*h+2*h) w≤ENNReal.ofReal C) →
      (∀ w∈bulk (δ/2),finiteOpenDensity W (2*h) w≤ENNReal.ofReal C) →
      ringOpenCountGap W L (ball (z+u/(s:ℂ)) (r/s))≤
        (8*C*Real.pi*r^2/c)*((h:ℝ)/(L:ℝ))+b*((W*L:ℕ):ℝ)^(-D) := by
  obtain ⟨a,ha,b,hb,hMain⟩ := exists_unfoldedDisk_cut_comparison_length hδ hδ' hD zero_lt_one hc hC
  refine ⟨a,ha,b,hb,?_⟩
  intro W L h hL hW hh hCollar hScale s hs hSN z hz u r hr hr' hBulk hOpen hOpen'
  let P := OpenPathPartition.single L
  have hM : P.minimumLength L := le_rfl
  have hCut := hMain P (by omega) hW (by omega) hh hCollar hM (by omega)
    (by rwa [Nat.mul_comm]) hs (by rwa [Nat.mul_comm]) hz u r hr hr' hBulk hOpen hOpen'
  simp_rw [fun A : BandMatrix W L ↦ configurationDiskCount_unfolded_eq_eigenvalueCountIn A hs z u r,
    fun A : BandMatrix W L ↦ P.configurationDiskCount_unfoldedRingLeaves_eq A hs] at hCut
  change ringOpenCountGap W L (ball (z+u/(s:ℂ)) (r/s))≤_ at hCut
  rwa [Nat.mul_comm L W] at hCut

set_option maxHeartbeats 1200000 in
/-- Uniform quantitative disk comparison for one cut, along a sequence
on which the collars occupy a vanishing fraction of the chain. -/
theorem exists_singleCut_diskControl_with_collar
    {δ D c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hD : 0≤D) (hc : 0<c)
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (hs : ∀ n,0<s n)
    (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤(s n)^2)
    (hS : Tendsto s atTop atTop)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L) :
    ∃ C≥0, ∃ b>0, ∃ a>0,
      let τ (n : ℕ) := poissonCollarBlocks a (W n) (W n*L n)
      Tendsto (fun n ↦ (τ n:ℝ)/(L n:ℝ)) atTop (𝓝 0) ∧
      ∀ R>0, ∀ᶠ n in atTop, ∀ z∈bulk δ, ∀ u : ℂ, ‖u‖≤R → ∀ r : ℝ, 0≤r → r≤R →
        ringOpenCountGap (W n) (L n) (ball (z+u/(s n:ℂ)) (r/s n))≤
          C*r^2*((τ n:ℝ)/(L n:ℝ))+b*((W n*L n:ℕ):ℝ)^(-D) := by
  obtain ⟨C,hC,B,hB,E,hE,M,hRing,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨a,ha,b,hb,hCut⟩ := exists_singleCut_unfoldedDisk_comparison hδ hδ'.le hD hc hC
  let τ (n : ℕ) := poissonCollarBlocks a (W n) (W n*L n)
  obtain ⟨hτ,hRatio,hCollar⟩ := poissonCollarBlocks_singleCut_scale ha W L hW hL hN hScale
  refine ⟨8*C*Real.pi/c,by positivity,b,hb,a,ha,hRatio,?_⟩
  intro R hR
  filter_upwards [hCollar,hτ.eventually_ge_atTop M,
    hS.eventually_ge_atTop (max R (16*R/δ))] with n hCollar hτM hSbig z hz u hu r hr hrr
  change M≤τ n at hτM
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hτ₀ : 0<τ n := poissonCollarBlocks_pos _ _ _
  have hr' : r/s n≤1 := div_le_one_of_le₀ (hrr.trans ((le_max_left _ _).trans hSbig)) (hs n).le
  have hBulk : (‖u‖+r)/s n≤δ/8 := by
    apply (div_le_iff₀ (hs n)).mpr
    have h' := (div_le_iff₀ hδ).mp ((le_max_right R _).trans hSbig)
    linarith
  have h := hCut (hL n) hW₀ hτ₀ hCollar (poissonCollarBlocks_log_le _ _ _)
    (hs n) (hSN n) hz u r hr hr' hBulk
    (hOpen (W n) (2*τ n+2*τ n) hW₀ (by omega))
    (hOpen (W n) (2*τ n) hW₀ (by omega))
  exact h.trans_eq (by ring)

theorem exists_singleCut_diskControl
    {δ D c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hD : 0≤D) (hc : 0<c)
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (hs : ∀ n,0<s n)
    (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤(s n)^2)
    (hS : Tendsto s atTop atTop)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L) :
    ∃ C≥0, ∃ b>0, ∃ τ : ℕ → ℕ, Tendsto (fun n ↦ (τ n:ℝ)/(L n:ℝ)) atTop (𝓝 0) ∧
      ∀ R>0, ∀ᶠ n in atTop, ∀ z∈bulk δ, ∀ u : ℂ, ‖u‖≤R → ∀ r : ℝ, 0≤r → r≤R →
        ringOpenCountGap (W n) (L n) (ball (z+u/(s n:ℂ)) (r/s n))≤
          C*r^2*((τ n:ℝ)/(L n:ℝ))+b*((W n*L n:ℕ):ℝ)^(-D) := by
  obtain ⟨C,hC,b,hb,a,ha,hRatio,h⟩ :=
    exists_singleCut_diskControl_with_collar hδ hδ' hD hc W L s hs hSN hS hW hL hN hScale
  exact ⟨C,hC,b,hb,fun n ↦ poissonCollarBlocks a (W n) (W n*L n),hRatio,h⟩

/-- The disk-count part of Proposition 5.3 for prescribed microscopic
disks in a fixed bulk disk. -/
theorem tendsto_ringOpenCountGap_disks
    {δ R : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hR : 0<R)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (r : ℕ → ℝ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    (hz : ∀ n,z n∈bulk δ) (hr : ∀ n,0≤r n)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((W n*L n:ℕ):ℝ)*r n≤R) :
    Tendsto (fun n ↦ ringOpenCountGap (W n) (L n) (ball (z n) (r n))) atTop (𝓝 0) := by
  let N (n : ℕ) : ℝ := (W n*L n:ℕ)
  let s (n : ℕ) := Real.sqrt (N n)
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNpos (n : ℕ) : 0<N n := by
    change 0<((W n*L n:ℕ):ℝ)
    exact_mod_cast (Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n)))
  have hs (n : ℕ) : 0<s n := Real.sqrt_pos.mpr (hNpos n)
  have hSn (n : ℕ) : 1*N n≤(s n)^2 := by simp [s,Real.sq_sqrt (hNpos n).le]
  obtain ⟨C,hC,b,hb,τ,hτ,hGap⟩ := exists_singleCut_diskControl hδ hδ' (D:=1)
    zero_le_one zero_lt_one W L s hs hSn (Real.tendsto_sqrt_atTop.comp hNr) hW hL hN hScale
  have hRate := (hτ.const_mul (C*R^2)).add ((tendsto_inv_atTop_zero.comp hNr).const_mul b)
  simp only [mul_zero,add_zero] at hRate
  refine squeeze_zero' (Eventually.of_forall (fun n ↦ ringOpenCountGap_nonneg _ _ _)) ?_ hRate
  filter_upwards [hGap R hR,hRadius] with n hn hRad
  have h := hn (z n) (hz n) 0 (by simpa using hR.le) (s n*r n) (mul_nonneg (hs n).le (hr n)) hRad
  rw [zero_div,add_zero,mul_div_cancel_left₀ _ (hs n).ne',Real.rpow_neg_one] at h
  apply h.trans
  apply add_le_add _ le_rfl
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (by positivity)
  exact pow_le_pow_left₀ (mul_nonneg (hs n).le (hr n)) hRad 2

end NHBandPoisson
