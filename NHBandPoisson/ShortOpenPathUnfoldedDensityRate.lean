module

public import NHBandPoisson.ShortOpenPathUnfoldedDensity
public import NHBandPoisson.UnfoldedRingDensityRate
public import NHBandPoisson.PoissonQuarterRootScale

/-! Quantitative density control, uniform over the possible lengths
of the independent short paths. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1250000 in
/-- A single comparison constant works for all admissible path lengths
at every sufficiently large system size. -/
theorem exists_shortOpenPath_ringDensityComparisonRate {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    ∃ C≥0,∀ᶠ n in atTop,∀ ℓ : ℕ,poissonPathBlocks (W n*L n)≤ℓ → ℓ≤L n → ∀ z∈bulk δ,
      |(finiteRingDensity (W n) ℓ z).toReal-(finiteOpenDensity (W n) ℓ z).toReal|≤
        C*((W n:ℝ)*Real.log ((W n*ℓ:ℕ):ℝ)/(ℓ:ℝ)) := by
  classical
  let k (n : ℕ) := poissonPathBlocks (W n*L n)
  let q (n ℓ : ℕ) := (W n:ℝ)*Real.log ((W n*ℓ:ℕ):ℝ)/(ℓ:ℝ)
  let d (n ℓ : ℕ) (z : ℂ) :=
    |(finiteRingDensity (W n) ℓ z).toReal-(finiteOpenDensity (W n) ℓ z).toReal|
  change ∃ C≥0,∀ᶠ n in atTop,∀ ℓ : ℕ,k n≤ℓ → ℓ≤L n → ∀ z∈bulk δ,d n ℓ z≤C*q n ℓ
  by_contra! hBad
  have hChoose (m : ℕ) : ∃ n, m≤n ∧ ∃ ℓ : ℕ,k n≤ℓ ∧ ℓ≤L n ∧ ∃ z∈bulk δ,(m:ℝ)*q n ℓ<d n ℓ z := by
    obtain ⟨n,hn,ht⟩ := ((hBad (m:ℝ) (Nat.cast_nonneg m)).and_eventually (eventually_ge_atTop m)).exists
    exact ⟨n,ht,hn⟩
  choose t ht ℓ hkℓ hℓL z hz hErr using hChoose
  have htTop : Tendsto t atTop atTop := Filter.tendsto_atTop.mpr fun m ↦
    (eventually_ge_atTop m).mono fun n hn ↦ hn.trans (ht n)
  let L' (m : ℕ) := max 4 (ℓ m)
  have hL' (m : ℕ) : 4≤L' m := le_max_left _ _
  have hSizes : ∀ᶠ m in atTop, k (t m)≤L' m ∧ L' m≤L (t m) :=
    Eventually.of_forall fun m ↦ ⟨(hkℓ m).trans (le_max_right _ _),max_le (hL (t m)) (hℓL m)⟩
  obtain ⟨hN',hCut⟩ := singleCutBandwidthScale_of_poissonPathLengths
    (W:=W ∘ t) (L:=L ∘ t) (L':=L') (fun m ↦ hW (t m)) (fun m ↦ hL (t m))
    hL' (hN.comp htTop) (hScale.comp htTop) hSizes
  obtain ⟨C,_,hC⟩ := exists_finiteRingOpenDensity_comparison_rate hδ hδ'
    (W ∘ t) L' (fun m ↦ hW (t m)) hL' hN' hCut
  have hK : Tendsto k atTop atTop := poissonPathBlocks_tendsto_atTop hW hL hN hScale
  obtain ⟨m,hm,hkm,hCm⟩ := (hC.and (((hK.comp htTop).eventually_ge_atTop 4).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C))).exists
  have hFour : 4≤ℓ m := hkm.trans (hkℓ m)
  have heq : L' m=ℓ m := max_eq_right hFour
  have hLe := hm (z m) (hz m)
  change d (t m) (L' m) (z m)≤C*q (t m) (L' m) at hLe
  rw [heq] at hLe
  have hQ : 0≤q (t m) (ℓ m) := by
    have hDim : 1≤W (t m)*ℓ m :=
      Nat.mul_pos (Nat.succ_le_iff.mp (hW (t m))) ((by decide : 0<4).trans_le hFour)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hDim)))
      (Nat.cast_nonneg _)
  exact (not_lt_of_ge (hLe.trans (mul_le_mul_of_nonneg_right hCm hQ))) (hErr m)

set_option maxHeartbeats 1700000 in
/-- Uniform relative density error for the short paths at the original
system's unfolding scale, uniformly in the admissible radius. -/
theorem exists_shortOpenPath_unfoldedDensity_sqrtRate_uniform_radius
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ReferenceRingDensityUpper δ C B)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    ∃ K≥0,∀ᶠ n in atTop,∀ R≥0,
      R*Real.sqrt ((W n:ℝ)*(poissonPathBlocks (W n*L n):ℝ)/((W n*L n:ℕ):ℝ)/c)≤δ/16 →
      ∀ ℓ : ℕ,poissonPathBlocks (W n*L n)≤ℓ → ℓ≤L n →
      ∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) R,
        let ν := bulkMeanDensityLimit (W n) z
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν)
        |(finiteOpenDensity (W n) ℓ (z+u/(s:ℂ))).toReal/ν-1|≤
          K*(1+R)*Real.sqrt (poissonBandwidthRatio (W n) (W n*L n)) := by
  obtain ⟨Ccut,hCcut,hCut⟩ := exists_shortOpenPath_ringDensityComparisonRate
    (δ:=δ/2) (by positivity) (by linarith) W L hW hL hN hScale
  obtain ⟨A,hA,α,hα,hDensity⟩ := exists_bulkMeanDensityLimit_rate
    (δ:=δ/2) (by positivity) (by linarith)
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  let β (n : ℕ) := poissonBandwidthRatio (W n) (N n)
  let q (n : ℕ) := (W n:ℝ)*(k n:ℝ)/(N n:ℝ)
  let H := (992*Real.exp 24/3)*C*(8/δ)
  have hH : 0≤H := by unfold H; positivity
  let K := (Ccut+3*A+H*Real.sqrt (2/c))/c
  have hBβ : Tendsto (fun n ↦ B*β n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul B
  have hKTop : Tendsto k atTop atTop := poissonPathBlocks_tendsto_atTop hW hL hN hScale
  have hEventually := eventually_poissonQuarterRoot_conditions (a:=1) zero_lt_one hα
    (c:=c) hδ 0 0 W L hW hL hN hScale
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [hCut,hEventually,hKTop.eventually_ge_atTop 6,
    (tendsto_order.mp hBβ).2 1 zero_lt_one] with n hCutN hCond hk₆ hBβ₁
  intro R hR hGeom ℓ hkℓ hℓL z hz u hu ν s
  obtain ⟨_,hN₄,hLog,_,_,hkL,_,hβ₁,hβexp,_⟩ := hCond
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hNr : 0<(N n:ℝ) := by exact_mod_cast (show 0<N n from Nat.mul_pos hW₀ hL₀)
  have hν := hLower (W n) hW₀ z hz
  have hν₀ : 0<ν := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hNr hν₀)
  obtain ⟨hk₀,hRatio,_⟩ := poissonPathBlocks_scale_bounds (N n) (W n) hN₄
  have hRatio' : (W n:ℝ)*Real.log (N n:ℝ)/(k n:ℝ)≤β n := hRatio
  have hLogW : Real.log (2*(W n:ℝ))≤Real.log (N n:ℝ) := by
    apply Real.log_le_log (by positivity)
    change 2*(W n:ℝ)≤((W n*L n:ℕ):ℝ)
    rw [Nat.cast_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((by decide : 2≤4).trans (hL n))) (Nat.cast_nonneg _)
  have hRef : B*(W n:ℝ)*Real.log (2*(W n:ℝ))≤(k n:ℝ) := by
    calc
      _≤B*((W n:ℝ)*Real.log (N n:ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hLogW (by positivity)
      _=B*((W n:ℝ)*Real.log (N n:ℝ)/(k n:ℝ))*(k n:ℝ) := by
        rw [mul_assoc B,div_mul_cancel₀ _ hk₀.ne']
      _≤B*β n*(k n:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio' hB) hk₀.le
      _≤_ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hBβ₁.le hk₀.le
  have hβ₀ : 0≤β n := poissonBandwidthRatio_nonneg (W n) ((by decide : 1≤4).trans hN₄)
  have hSqrtβ : β n≤Real.sqrt (β n) := by
    have he := Real.sqrt_le_sqrt hβ₁
    rw [Real.sqrt_one] at he
    calc
      _=Real.sqrt (β n)*Real.sqrt (β n) := by rw [← pow_two,Real.sq_sqrt hβ₀]
      _≤_ := mul_le_of_le_one_right (Real.sqrt_nonneg _) he
  obtain ⟨_,hq,_,hInv⟩ := poissonPathErrors_le_bandwidthRatio (a:=1) zero_le_one hc hR (hW n) hN₄ hLog
  have hq' : q n≤2*β n := hq
  have hInv' : (N n:ℝ)⁻¹≤β n := hInv
  have hSqrtQ : Real.sqrt (q n/c)≤Real.sqrt (2/c)*Real.sqrt (β n) := by
    calc
      _≤Real.sqrt ((2*β n)/c) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hq' hc.le)
      _=_ := by rw [show (2*β n)/c=(2/c)*β n by ring,Real.sqrt_mul (by positivity : 0≤2/c)]
  let ζ := u/(s:ℂ)
  have huNorm : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hu
  have hShiftNorm : ‖ζ‖*Real.sqrt ((W n*k n:ℕ):ℝ)≤R*Real.sqrt (q n/c) := by
    change ‖u/(s:ℂ)‖*Real.sqrt ((W n*k n:ℕ):ℝ)≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul huNorm (sqrt_referenceSize_div_unfoldingScale_le hW₀ hL₀ (k n) hc hν)
      (by positivity) hR
  obtain ⟨hShift,hVar⟩ := finiteRingDensity_shift_le_of_bulk_upper hδ hδ'.le hW₀
    ((by decide : 4≤6).trans hk₆) (hUpper _ _ hW₀ hk₆ hRef) hz (hShiftNorm.trans hGeom)
  have hz' : z∈bulk (δ/2) := by
    change ‖z‖^2≤1-δ at hz
    change ‖z‖^2≤1-δ/2
    linarith
  have hExp := (poisson_referenceDensity_exp_le_inv_power hα (p:=1) zero_le_one
    hW₀ hL₀ hN₄ hkL hβexp).2
  rw [Real.rpow_neg_one] at hExp
  have hTail (j : ℕ) (hj : k n≤j) :
      A*(W n:ℝ)^636*Real.exp (-α*(j:ℝ)/W n)≤A*Real.sqrt (β n) := by
    have hj' : (k n:ℝ)≤j := by exact_mod_cast hj
    have ht := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left hj' (neg_nonpos.mpr hα.le)) (Nat.cast_nonneg (W n)))
    calc
      _≤A*((W n:ℝ)^636*Real.exp (-α*(k n:ℝ)/W n)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hA.le
      _≤_ := mul_le_mul_of_nonneg_left (hExp.trans (hInv'.trans hSqrtβ)) hA.le
  have hRatioℓ : (W n:ℝ)*Real.log ((W n*ℓ:ℕ):ℝ)/(ℓ:ℝ)≤β n := by
    have hDim : (0:ℝ)<((W n*ℓ:ℕ):ℝ) := by
      exact_mod_cast Nat.mul_pos hW₀ ((by decide : 0<6).trans_le (hk₆.trans hkℓ))
    have hDimL : ((W n*ℓ:ℕ):ℝ)≤(N n:ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (W n) hℓL
    calc
      _≤(W n:ℝ)*Real.log (N n:ℝ)/(ℓ:ℝ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hDim hDimL) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _≤(W n:ℝ)*Real.log (N n:ℝ)/(k n:ℝ) := div_le_div_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hk₀ (by exact_mod_cast hkℓ)
      _≤_ := hRatio'
  let d (j : ℕ) (w : ℂ) := (finiteRingDensity (W n) j w).toReal
  let a := (finiteOpenDensity (W n) ℓ (z+ζ)).toReal
  let v (w : ℂ) := bulkMeanDensityLimit (W n) w
  have h1 : |a-d ℓ (z+ζ)|≤Ccut*Real.sqrt (β n) := by
    rw [abs_sub_comm a]
    exact (hCutN ℓ hkℓ hℓL (z+ζ) hShift).trans
      (mul_le_mul_of_nonneg_left (hRatioℓ.trans hSqrtβ) hCcut)
  have h2 : |d ℓ (z+ζ)-v (z+ζ)|≤A*Real.sqrt (β n) :=
    (hDensity _ hW₀ ℓ (hk₆.trans hkℓ) _ hShift).trans (hTail ℓ hkℓ)
  have h3 : |v (z+ζ)-d (k n) (z+ζ)|≤A*Real.sqrt (β n) := by
    rw [abs_sub_comm]
    exact (hDensity _ hW₀ (k n) hk₆ _ hShift).trans (hTail (k n) le_rfl)
  have h4 : |d (k n) (z+ζ)-d (k n) z|≤(H*(R*Real.sqrt (2/c)))*Real.sqrt (β n) := by
    refine hVar.trans ((mul_le_mul_of_nonneg_left (hShiftNorm.trans
      (mul_le_mul_of_nonneg_left hSqrtQ hR)) hH).trans_eq ?_)
    ring
  have h5 : |d (k n) z-ν|≤A*Real.sqrt (β n) :=
    (hDensity _ hW₀ (k n) hk₆ _ hz').trans (hTail (k n) le_rfl)
  let e := (Ccut+3*A+H*(R*Real.sqrt (2/c)))*Real.sqrt (β n)
  have hAbs : |a-ν|≤e := by
    have h₁ := abs_sub_le a (d ℓ (z+ζ)) ν
    have h₂ := abs_sub_le (d ℓ (z+ζ)) (v (z+ζ)) ν
    have h₃ := abs_sub_le (v (z+ζ)) (d (k n) (z+ζ)) ν
    have h₄ := abs_sub_le (d (k n) (z+ζ)) (d (k n) z) ν
    dsimp only [e]
    linarith only [h1,h2,h3,h4,h5,h₁,h₂,h₃,h₄]
  change |a/ν-1|≤K*(1+R)*Real.sqrt (β n)
  rw [div_sub_one hν₀.ne',abs_div,abs_of_pos hν₀]
  refine ((div_le_div_of_nonneg_right hAbs hν₀.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hAbs) hc hν)).trans ?_
  let T := Real.sqrt (2/c)
  have hCoeff : Ccut+3*A+H*(R*T)≤(Ccut+3*A+H*T)*(1+R) := by
    nlinarith only [mul_nonneg (show 0≤Ccut+3*A by positivity) hR,
      mul_nonneg hH (show 0≤T from Real.sqrt_nonneg _)]
  calc
    _=((Ccut+3*A+H*(R*T))/c)*Real.sqrt (β n) := by unfold e T; ring
    _≤(((Ccut+3*A+H*T)*(1+R))/c)*Real.sqrt (β n) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCoeff hc.le) (Real.sqrt_nonneg _)
    _=_ := by unfold K T; ring

theorem exists_shortOpenPath_unfoldedDensity_sqrtRate
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ReferenceRingDensityUpper δ C B)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {R : ℝ} (hR : 0≤R) :
    ∃ K≥0,∀ᶠ n in atTop,∀ ℓ : ℕ,poissonPathBlocks (W n*L n)≤ℓ → ℓ≤L n →
      ∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) R,
        let ν := bulkMeanDensityLimit (W n) z
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν)
        |(finiteOpenDensity (W n) ℓ (z+u/(s:ℂ))).toReal/ν-1|≤
          K*Real.sqrt (poissonBandwidthRatio (W n) (W n*L n)) := by
  obtain ⟨K,hK,hRate⟩ := exists_shortOpenPath_unfoldedDensity_sqrtRate_uniform_radius
    hδ hδ' hc hC hB hLower hUpper W L hW hL hN hScale
  refine ⟨K*(1+R),by positivity,?_⟩
  filter_upwards [hRate,eventually_poissonQuarterRoot_conditions (a:=1) (α:=1)
    zero_lt_one zero_lt_one (c:=c) hδ R 0 W L hW hL hN hScale] with n hn hSize
  obtain ⟨_,_,_,_,_,_,_,_,_,hGeo⟩ := hSize
  exact hn R hR hGeo

end NHBandPoisson
