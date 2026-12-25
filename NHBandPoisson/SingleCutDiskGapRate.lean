module

public import NHBandPoisson.SingleCutDiskLimit
public import NHBandPoisson.PoissonBandwidthErrorBounds

/-! The expected count discrepancy across one seam is bounded by the
single-cut bandwidth ratio and a prescribed inverse power of the size. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

noncomputable def singleCutBandwidthRatio (W N : ℕ) : ℝ :=
  (W:ℝ)^2*Real.log (N:ℝ)/(N:ℝ)

theorem singleCutBandwidthRatio_le_poissonBandwidthRatio_sq (W N : ℕ)
    (hLog : 1≤Real.log (N:ℝ)) :
    singleCutBandwidthRatio W N≤poissonBandwidthRatio W N ^ 2 := by
  let G := Real.log (N:ℝ)
  have hG : 0≤G := zero_le_one.trans hLog
  have hPow : G≤(G^(3/2:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hG]
    calc
      _=G^(1:ℝ) := (Real.rpow_one _).symm
      _≤_ := Real.rpow_le_rpow_of_exponent_le hLog (by norm_num)
  unfold singleCutBandwidthRatio poissonBandwidthRatio
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (sq_nonneg _)) (Nat.cast_nonneg _)

theorem inv_size_le_singleCutBandwidthRatio {W N : ℕ} (hW : 1≤W) (hLog : 1≤Real.log (N:ℝ)) :
    (N:ℝ)⁻¹≤singleCutBandwidthRatio W N := by
  unfold singleCutBandwidthRatio
  rw [← one_div]
  have hW' : (1:ℝ)≤W := by exact_mod_cast hW
  exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW') hLog) (Nat.cast_nonneg _)

set_option maxHeartbeats 1350000 in
theorem exists_cutPair_unfoldedDiskGap_rate_of_small_shifts {δ p c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hp : 0≤p) (hc : 0<c)
    {ν : ℕ→ℂ→ℝ} (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    ∃ A≥0,∃ b>0,∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    SingleCutBandwidthScale W L →
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (u : ℂ) (r : ℝ),0≤r →
      let N := W n*L n
      let s := Real.sqrt ((N:ℝ)*ν (W n) z)
      let X (X' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues X' j-z)
      let Y (X' : BandMatrix (W n) (L n)) := X (cutPeriodicWrap X')
      r/s≤1 → (‖u‖+r)/s≤δ/8 →
      (∫ X',|configurationDiskCount (X X') u r-configurationDiskCount (Y X') u r|
        ∂matrixLaw (W n) (L n))≤A*r^2*singleCutBandwidthRatio (W n) N+b*(N:ℝ)^(-p) := by
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨a,ha,b,hb,hCut⟩ := exists_singleCut_unfoldedDisk_comparison hδ hδ'.le hp hc hC
  let A := (8*C*Real.pi/c)*(a+2)
  refine ⟨A,by unfold A; positivity,b,hb,?_⟩
  intro W L hW hL hN hScale
  let N (n : ℕ) := W n*L n
  let h (n : ℕ) := poissonCollarBlocks a (W n) (N n)
  obtain ⟨hhTop,_,hhL⟩ := poissonCollarBlocks_singleCut_scale ha W L hW hL hN hScale
  have hLogTop : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hhTop.eventually_ge_atTop M,hhL,hLogTop.eventually_ge_atTop 1] with n hhM hhL hLog
  intro z hz u r hr N' s X Y hSmall hBulk
  have hh : 0<h n := poissonCollarBlocks_pos a (W n) (N n)
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hLr : 0<(L n:ℝ) := by exact_mod_cast hL₀
  have hNr : 0<(N n:ℝ) := by
    change (0:ℝ)<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hν' := hν (W n) (hW n) z hz
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hNr (hc.trans_le hν'))
  have hSN : c*(N n:ℝ)≤s^2 := by
    have he : s^2=(N n:ℝ)*ν (W n) z := Real.sq_sqrt (mul_nonneg hNr.le (hc.le.trans hν'))
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν' hNr.le
  have hM : M≤h n := hhM
  have hGap := hCut (hL n) hW₀ hh hhL (poissonCollarBlocks_log_le _ _ _) hs hSN hz u r hr hSmall hBulk
    (hOpen (W n) _ hW₀ (by omega)) (hOpen (W n) _ hW₀ (by omega))
  have hRatio : (h n:ℝ)/(L n:ℝ)≤(a+2)*singleCutBandwidthRatio (W n) (N n) := by
    calc
      _≤(a+2)*((W n:ℝ)*Real.log (N n:ℝ))/(L n:ℝ) :=
        div_le_div_of_nonneg_right (poissonCollarBlocks_le_of_log_ge_one ha.le (hW n) hLog) hLr.le
      _=_ := by
        unfold singleCutBandwidthRatio N
        push_cast
        field_simp [show (W n:ℝ)≠0 by positivity,hLr.ne']
  have he (X' : BandMatrix (W n) (L n)) :
      configurationDiskCount (X X') u r=(eigenvalueCountIn X' (ball (z+u/(s:ℂ)) (r/s)):ℝ) :=
    configurationDiskCount_unfolded_eq_eigenvalueCountIn X' hs z u r
  simp_rw [show Y=X ∘ cutPeriodicWrap from rfl,Function.comp_apply,he]
  change ringOpenCountGap (W n) (L n) (ball (z+u/(s:ℂ)) (r/s))≤_
  exact hGap.trans (by
    apply add_le_add _ le_rfl
    exact (mul_le_mul_of_nonneg_left hRatio (by positivity)).trans_eq (by unfold A; ring))

theorem exists_cutPair_unfoldedDiskGap_rate {δ p c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hp : 0≤p) (hc : 0<c)
    {ν : ℕ→ℂ→ℝ} (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    ∃ A≥0,∃ b>0,∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    SingleCutBandwidthScale W L →
    ∀ R>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ (u : ℂ) (r : ℝ),0≤r → ‖u‖+r≤R →
      let N := W n*L n
      let s := Real.sqrt ((N:ℝ)*ν (W n) z)
      let X (X' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues X' j-z)
      let Y (X' : BandMatrix (W n) (L n)) := X (cutPeriodicWrap X')
      (∫ X',|configurationDiskCount (X X') u r-configurationDiskCount (Y X') u r|
        ∂matrixLaw (W n) (L n))≤A*r^2*singleCutBandwidthRatio (W n) N+b*(N:ℝ)^(-p) := by
  obtain ⟨A,hA,b,hb,hRate⟩ := exists_cutPair_unfoldedDiskGap_rate_of_small_shifts hδ hδ' hp hc hν
  refine ⟨A,hA,b,hb,?_⟩
  intro W L hW hL hN hScale R hR
  let t (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*c)
  obtain ⟨ht,htTop,_⟩ := singleCut_unfoldingScale hc W L (fun _ ↦ c) hW hL (fun _ ↦ le_rfl) hN hScale
  filter_upwards [hRate W L hW hL hN hScale,htTop.eventually_ge_atTop (max R (8*R/δ))]
    with n hn htBig
  intro z hz u r hr hu N s X Y
  have htS : t n≤s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hν _ (hW n) z hz) (Nat.cast_nonneg _))
  have hs : 0<s := (ht n).trans_le htS
  have hSmall : r/s≤1 := (div_le_one₀ hs).mpr
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hu.trans ((le_max_left _ _).trans (htBig.trans htS))))
  have hBulk : (‖u‖+r)/s≤δ/8 := by
    apply (div_le_iff₀ hs).mpr
    have he := (div_le_iff₀ hδ).mp ((le_max_right R _).trans (htBig.trans htS))
    linarith
  exact hn z hz u r hr hSmall hBulk

end NHBandPoisson
