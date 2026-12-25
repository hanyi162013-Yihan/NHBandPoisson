module

public import NHBandPoisson.PoissonUnfoldedOpenWindowMeanLimit
public import NHBandPoisson.PoissonBandwidthErrorBounds

/-! Each short path satisfies the single-cut density scale uniformly
over the path lengths used for Theorem 1.4. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem poissonPathBlocks_tendsto_atTop {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ poissonPathBlocks (W n*L n)) atTop atTop := by
  obtain ⟨hTop,_,_,hSizes⟩ :=
    poissonCollarBlocks_scale (a:=1) zero_lt_one W L hW hL hN hScale
  apply Filter.tendsto_atTop.mpr
  intro m
  filter_upwards [hTop.eventually_ge_atTop m,hSizes] with n hn hsn
  exact hn.trans ((by omega : poissonCollarBlocks 1 (W n) (W n*L n)≤
    2*poissonCollarBlocks 1 (W n) (W n*L n)).trans hsn.2.1)

set_option maxHeartbeats 1050000 in
theorem singleCutBandwidthScale_of_poissonPathLengths {W L L' : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hL' : ∀ n,4≤L' n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (hSizes : ∀ᶠ n in atTop,poissonPathBlocks (W n*L n)≤L' n ∧ L' n≤L n) :
    Tendsto (fun n ↦ W n*L' n) atTop atTop ∧ SingleCutBandwidthScale W L' := by
  let N (n : ℕ) := W n*L n
  let N' (n : ℕ) := W n*L' n
  let k (n : ℕ) := poissonPathBlocks (N n)
  have hK := poissonPathBlocks_tendsto_atTop hW hL hN hScale
  constructor
  · apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [hK.eventually_ge_atTop m,hSizes] with n hn hsn
    exact (hn.trans hsn.1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_le_iff.mp (hW n)))
  · have hRatio := (poissonPathBlocks_scale_tendsto N W hN hScale).1
    unfold SingleCutBandwidthScale
    apply squeeze_zero' ?_ ?_ hRatio
    · apply Eventually.of_forall
      intro n
      have hN₁ : 1≤N' n := Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.succ_le_iff.mp (hW n))
        ((by decide : 0<4).trans_le (hL' n)))
      exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hN₁))) (Nat.cast_nonneg _)
    · filter_upwards [hSizes,hK.eventually_ge_atTop 1] with n hn hk
      have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
      have hL₀ : 0<L' n := (by decide : 0<4).trans_le (hL' n)
      have hNr : 0<(N' n:ℝ) := by
        change (0:ℝ)<((W n*L' n:ℕ):ℝ)
        exact_mod_cast Nat.mul_pos hW₀ hL₀
      have hM : (N' n:ℝ)≤N n := by
        change ((W n*L' n:ℕ):ℝ)≤((W n*L n:ℕ):ℝ)
        exact_mod_cast Nat.mul_le_mul_left (W n) hn.2
      have hLog := Real.log_le_log hNr hM
      have hk₀ : 0<(k n:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hk)
      have hkL : (k n:ℝ)≤L' n := by exact_mod_cast hn.1
      have hNR₁ : (1:ℝ)≤N n := by
        change (1:ℝ)≤((W n*L n:ℕ):ℝ)
        exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW₀ ((by decide : 0<4).trans_le (hL n)))
      calc
        _=(W n:ℝ)*Real.log (N' n:ℝ)/(L' n:ℝ) := by
          change (W n:ℝ)^2*Real.log (N' n:ℝ)/(N' n:ℝ)=_
          unfold N'
          push_cast
          field_simp [show (W n:ℝ)≠0 by positivity,show (L' n:ℝ)≠0 by positivity]
        _≤(W n:ℝ)*Real.log (N n:ℝ)/(L' n:ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _≤_ := div_le_div_of_nonneg_left
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hNR₁)) hk₀ hkL

set_option maxHeartbeats 1750000 in
theorem eventually_shortOpenPath_unfoldedDensity_close
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ReferenceRingDensityUpper δ C B)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ ℓ : ℕ,poissonPathBlocks (W n*L n)≤ℓ → ℓ≤L n →
      ∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) R,
        let ν := bulkMeanDensityLimit (W n) z
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν)
        |(finiteOpenDensity (W n) ℓ (z+u/(s:ℂ))).toReal/ν-1|<ε := by
  classical
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  let s (n : ℕ) (z : ℂ) := Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) z)
  let d (n ℓ : ℕ) (z u : ℂ) :=
    (finiteOpenDensity (W n) ℓ (z+u/(s n z:ℂ))).toReal/bulkMeanDensityLimit (W n) z
  let F (n : ℕ) := ∃ ℓ : ℕ,k n≤ℓ ∧ ℓ≤L n ∧
    ∃ z∈bulk δ,∃ u∈closedBall (0:ℂ) R,ε≤|d n ℓ z u-1|
  let ℓ (n : ℕ) := max 4 (if h : F n then h.choose else k n)
  have hℓ (n : ℕ) : 4≤ℓ n := le_max_left _ _
  have hK := poissonPathBlocks_tendsto_atTop hW hL hN hScale
  obtain ⟨_,_,_,hPath⟩ := poissonCollarBlocks_scale (a:=1) zero_lt_one W L hW hL hN hScale
  have hSizes : ∀ᶠ n in atTop,k n≤ℓ n ∧ ℓ n≤L n := by
    filter_upwards [hPath] with n hn
    unfold ℓ
    split_ifs with h
    · exact ⟨h.choose_spec.1.trans (le_max_right _ _),max_le (hL n) h.choose_spec.2.1⟩
    · exact ⟨le_max_right _ _,max_le (hL n) hn.2.2.1⟩
  obtain ⟨hN',hCut⟩ :=
    singleCutBandwidthScale_of_poissonPathLengths hW hL hℓ hN hScale hSizes
  have hU := singleCut_unfoldedOpenDensity_tendstoUniformlyOn hδ hδ' hc hC hB hLower hUpper
    W ℓ hW hℓ hN' hCut hR
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε,hK.eventually_ge_atTop 4,hSizes] with n hn hk hSizesN
  have hNo : ¬F n := by
    intro hF
    obtain ⟨hkle,hLle,z,hz,u,hu,hErr⟩ := hF.choose_spec
    have hEq : ℓ n=hF.choose := by
      unfold ℓ
      rw [dite_eq_left hF,max_eq_right (hk.trans hkle)]
    let ν := bulkMeanDensityLimit (W n) z
    let t := Real.sqrt (((W n*ℓ n:ℕ):ℝ)*ν)
    have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
    have hν : 0<ν := hc.trans_le (hLower (W n) hW₀ z hz)
    have ht : 0<t := Real.sqrt_pos_of_pos (mul_pos (by
      exact_mod_cast Nat.mul_pos hW₀ ((by decide : 0<4).trans_le (hℓ n))) hν)
    have hts : t≤s n z := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left (W n) hSizesN.2) hν.le
    have hs : 0<s n z := ht.trans_le hts
    let v := ((t/s n z:ℝ):ℂ)*u
    have hv : v∈closedBall (0:ℂ) R := by
      have hu' : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hu
      rw [mem_closedBall,dist_zero_right]
      unfold v
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht.le hs.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one₀ hs).mpr hts)).trans hu'
    have hvEq : v/(t:ℂ)=u/(s n z:ℂ) := by
      unfold v
      rw [Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr hs.ne']
    have he := hn (z,v) (show (z,v)∈bulk δ×ˢclosedBall (0:ℂ) R from ⟨hz,hv⟩)
    rw [dist_comm,Real.dist_eq] at he
    change |(finiteOpenDensity (W n) (ℓ n) (z+v/(t:ℂ))).toReal/ν-1|<ε at he
    rw [hvEq,hEq] at he
    exact (not_lt_of_ge hErr) he
  intro l hl hL' z hz u hu
  exact lt_of_not_ge (fun he ↦ hNo ⟨l,hl,hL',z,hz,u,hu,he⟩)

end NHBandPoisson
