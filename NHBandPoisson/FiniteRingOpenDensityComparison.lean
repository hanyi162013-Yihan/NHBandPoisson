module

public import NHBandPoisson.RingOpenDensityBallMeans
public import NHBandPoisson.OpenDensityLocalVariation

/-! A single cut preserves the finite mean density throughout the bulk
at the bandwidth of Proposition 5.3. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1200000 in
/-- A one-seam cut changes the bulk density by at most a constant
times the relative length of the collars. -/
theorem exists_finiteRingOpenDensity_comparison_rate
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L) :
    ∃ C≥0,∀ᶠ n in atTop,∀ z∈bulk δ,
      |(finiteRingDensity (W n) (L n) z).toReal-(finiteOpenDensity (W n) (L n) z).toReal|≤
        C*((W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)/(L n:ℝ)) := by
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let s (n : ℕ) := Real.sqrt (N n)
  have hN₀ (n : ℕ) : 0<N n := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n))
  have hs (n : ℕ) : 0<s n := Real.sqrt_pos.mpr (hN₀ n)
  have hs₂ (n : ℕ) : (s n)^2=N n := Real.sq_sqrt (hN₀ n).le
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hsTop : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hNr
  have hSN (n : ℕ) : 1*N n≤(s n)^2 := by rw [one_mul,hs₂]
  obtain ⟨C,hC,hDensity⟩ := exists_eventually_cutPair_density_upper hδ hδ' W L hW hL hN hScale
  obtain ⟨A,hA,b,hb,a,ha,hτ,hGap⟩ := exists_singleCut_diskControl_with_collar hδ hδ' (D:=3)
    (by norm_num) zero_lt_one W L s hs hSN hsTop hW hL hN hScale
  let τ (n : ℕ) := poissonCollarBlocks a (W n) (W n*L n)
  let H := 992*Real.exp 24/3
  let K := H*C
  have hH : 0≤H := by unfold H; positivity
  have hK : 0≤K := mul_nonneg hH hC
  let C₀ := (A/Real.pi)*(a+2)+(2*K+b/Real.pi)
  refine ⟨C₀,by unfold C₀; positivity,?_⟩
  have hLog : Tendsto (fun n ↦ Real.log (N n)) atTop atTop := Real.tendsto_log_atTop.comp hNr
  filter_upwards [hDensity,hGap 1 zero_lt_one,hsTop.eventually_ge_atTop (8/δ),
    hNr.eventually_ge_atTop 2,hLog.eventually_ge_atTop 1] with n hD hG hBig hN₂ hLog₁ z hz
  let t := (N n)⁻¹
  have ht : 0<t := inv_pos.mpr (hN₀ n)
  have htHalf : t≤1/2 := by
    rw [one_div]
    exact (inv_le_inv₀ (hN₀ n) (by norm_num : (0:ℝ)<2)).mpr hN₂
  let R := 1/s n
  let r := t/s n
  have hR : 0<R := one_div_pos.mpr (hs n)
  have hr : 0<r := div_pos ht (hs n)
  have hrHalf : r≤R/2 := by
    have he : (1/s n)/2=(1/2)/s n := by rw [div_div,div_div,mul_comm (s n)]
    change t/s n≤(1/s n)/2
    rw [he]
    exact div_le_div_of_nonneg_right htHalf (hs n).le
  have hRScale : N n*R^2≤4 := by
    unfold R
    rw [div_pow,one_pow,hs₂,mul_one_div_cancel (hN₀ n).ne']
    norm_num
  have hBall : ball z R⊆bulk (δ/2) := by
    have hGeo : (‖(0:ℂ)‖+1)/s n≤δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ (hs n)).mpr
      have hi := (div_le_iff₀ hδ).mp hBig
      linarith
    have h := unfolded_closedBall_subset_bulk hδ hδ'.le (hs n) hz hGeo
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans h
  let dR (w : ℂ) := (finiteRingDensity (W n) (L n) w).toReal
  let dO (w : ℂ) := (finiteOpenDensity (W n) (L n) w).toReal
  have hw : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hℓ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hdR : Continuous dR := continuous_finiteRingDensity_toReal hw hℓ
  have hdO : Continuous dO := continuous_finiteOpenDensity_toReal hw hℓ
  have hErr {d : ℂ→ℝ} (hd : Continuous d) (hC₀ : ∀ w∈ball z R,d w≤C)
      (hVar : ∀ ζ : ℂ,‖ζ‖≤R/2 →
        |d (z+ζ)-d z|≤H*(‖ζ‖/R)*densityBallMean d z R) :
      |densityBallMean d z r-d z|≤K*t := by
    have hMean : densityBallMean d z R≤C := densityBallMean_le hd z hR hC₀
    apply abs_densityBallMean_sub_le hd z hr
    intro w hw'
    let ζ := w-z
    have hNorm : ‖ζ‖<r := by simpa only [mem_ball,dist_eq_norm] using hw'
    have hζ : ‖ζ‖≤R/2 := hNorm.le.trans hrHalf
    have hRatio : ‖ζ‖/R≤t := by
      apply (div_le_iff₀ hR).mpr
      change ‖ζ‖≤t*(1/s n)
      rw [mul_one_div]
      exact hNorm.le
    have hV := hVar ζ hζ
    have he : z+ζ=w := by unfold ζ; abel
    rw [he] at hV
    calc
      _≤H*(‖ζ‖/R)*densityBallMean d z R := hV
      _≤H*(‖ζ‖/R)*C := mul_le_mul_of_nonneg_left hMean (by positivity)
      _≤H*t*C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hH) hC
      _=K*t := by unfold K; ring
  have hRerr := hErr hdR
    (fun w hw' ↦ ENNReal.toReal_le_of_le_ofReal hC (hD w (hBall hw')).1)
    (fun ζ hζ ↦ (finiteRingDensity_local_variation hw (hL n) z hR hRScale hζ).2)
  have hOerr := hErr hdO
    (fun w hw' ↦ ENNReal.toReal_le_of_le_ofReal hC (hD w (hBall hw')).2)
    (fun ζ hζ ↦ (finiteOpenDensity_local_variation hw hℓ z hR hRScale hζ).2)
  have hCut := hG z hz 0 (by simp) t ht.le (htHalf.trans (by norm_num))
  simp only [zero_div,add_zero] at hCut
  change ringOpenCountGap (W n) (L n) (ball z r)≤
    A*t^2*((τ n:ℝ)/(L n:ℝ))+b*(N n)^(-(3:ℝ)) at hCut
  have hDen : N n*(Real.pi*r^2)=Real.pi*t^2 := by
    unfold r
    rw [div_pow,hs₂]
    field_simp [(hN₀ n).ne']
  let J := (τ n:ℝ)/(L n:ℝ)
  have hClose : |densityBallMean dR z r-densityBallMean dO z r|≤A/Real.pi*J+(b/Real.pi)*t := by
    have h := abs_ringOpenDensityBallMeans_sub_le hw hℓ z hr
    change _≤ringOpenCountGap (W n) (L n) (ball z r)/(N n*(Real.pi*r^2)) at h
    rw [hDen] at h
    refine h.trans ((div_le_div_of_nonneg_right hCut (by positivity)).trans_eq ?_)
    change (A*t^2*J+b*(N n)^(-(3:ℝ)))/(Real.pi*t^2)=A/Real.pi*J+(b/Real.pi)*t
    rw [Real.rpow_neg (hN₀ n).le,Real.rpow_ofNat]
    unfold t
    field_simp [(hN₀ n).ne',Real.pi_ne_zero]
  let Q := (W n:ℝ)*Real.log (N n)/(L n:ℝ)
  have hLr : 0<(L n:ℝ) := by exact_mod_cast hℓ
  have hJ : J≤(a+2)*Q := by
    have htaux := poissonCollarBlocks_le_of_log_ge_one ha.le (hW n) hLog₁
    exact (div_le_div_of_nonneg_right htaux hLr.le).trans_eq (by unfold Q; ring)
  have hW₁ : (1:ℝ)≤W n := by exact_mod_cast hW n
  have hLN : (L n:ℝ)≤N n := by
    dsimp only [N]
    exact_mod_cast Nat.le_mul_of_pos_left (L n) hw
  have hT : t≤Q := calc
    t≤(L n:ℝ)⁻¹ := (inv_le_inv₀ (hN₀ n) hLr).mpr hLN
    _=1/(L n:ℝ) := (one_div _).symm
    _≤Q := div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hW₁ hLog₁) hLr.le
  change |dR z-dO z|≤C₀*Q
  have hTri := (abs_sub_le (dR z) (densityBallMean dR z r) (dO z)).trans
    (add_le_add_right (abs_sub_le (densityBallMean dR z r) (densityBallMean dO z r) (dO z)) _)
  rw [abs_sub_comm (dR z) (densityBallMean dR z r)] at hTri
  refine hTri.trans ?_
  calc
    _≤K*t+(A/Real.pi*J+(b/Real.pi)*t+K*t) :=
      add_le_add hRerr (add_le_add hClose hOerr)
    _=(A/Real.pi)*J+(2*K+b/Real.pi)*t := by ring
    _≤(A/Real.pi)*((a+2)*Q)+(2*K+b/Real.pi)*Q :=
      add_le_add (mul_le_mul_of_nonneg_left hJ (by positivity))
        (mul_le_mul_of_nonneg_left hT (by positivity))
    _=C₀*Q := by unfold C₀; ring

theorem finiteRingOpenDensity_tendstoUniformlyOn
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L) :
    ∀ ε>0,∀ᶠ n in atTop,∀ z∈bulk δ,
      |(finiteRingDensity (W n) (L n) z).toReal-(finiteOpenDensity (W n) (L n) z).toReal|<ε := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := exists_finiteRingOpenDensity_comparison_rate hδ hδ' W L hW hL hN hScale
  have hRate := (singleCutBandwidthScale_widthLogRatio hW hL hScale).const_mul C
  rw [mul_zero] at hRate
  filter_upwards [h,(tendsto_order.mp hRate).2 ε hε] with n hn hs z hz
  exact (hn z hz).trans_lt hs

/-- The ordinary finite path density approaches the periodic infinite
density uniformly across the bulk at the bandwidth of Proposition 5.3. -/
theorem finiteOpenDensity_tendstoUniformlyOn_bulkMeanDensityLimit
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L) :
    ∀ ε>0,∀ᶠ n in atTop,∀ z∈bulk δ,
      |(finiteOpenDensity (W n) (L n) z).toReal-bulkMeanDensityLimit (W n) z|<ε := by
  intro ε hε
  have hO := finiteRingOpenDensity_tendstoUniformlyOn hδ hδ' W L hW hL hN hScale (ε/2) (by positivity)
  have hR := finiteRingDensity_tendstoUniformlyOn_of_widthLogRatio hδ hδ' W L hW hL hN
    (singleCutBandwidthScale_widthLogRatio hW hL hScale) (ε/2) (by positivity)
  filter_upwards [hO,hR] with n hn hr z hz
  have hh := abs_sub_le (finiteOpenDensity (W n) (L n) z).toReal
    (finiteRingDensity (W n) (L n) z).toReal (bulkMeanDensityLimit (W n) z)
  rw [abs_sub_comm (finiteOpenDensity (W n) (L n) z).toReal
    (finiteRingDensity (W n) (L n) z).toReal] at hh
  exact hh.trans_lt (by linarith [hn z hz,hr z hz])

end NHBandPoisson
