module

public import NHBandPoisson.PoissonPathWindowPositionLimit
public import NHBandPoisson.ShortOpenPathUnfoldedDensityRate

/-! A quantitative total variation bound for the cut-path point
configurations, uniform over Borel windows in a fixed disk. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson

def BulkPoissonPathWindowPositionQuarterRootRate : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ P : ∀ n,OpenPathPartition (L n),
      (∀ᶠ n in atTop,
        (P n).minimumLength (poissonPathBlocks (W n*L n)) ∧
        ∀ l : (P n).Leaf,(P n).leafLength l≤2*poissonPathBlocks (W n*L n)) →
      ∀ R>0,∃ H≥0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ B : Set ℂ,
        MeasurableSet B → ∀ hBb : Bornology.IsBounded B,B⊆ball 0 R →
          ∀ S : Set PlanarVagueMeasure,MeasurableSet S →
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            |((matrixLaw (W n) (L n)).map ((P n).unfoldedRingLeafWindowConfiguration s z B)).real S-
              (windowLaw B hBb:Measure PlanarVagueMeasure).real S|≤
                H * poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ)

set_option maxHeartbeats 1550000 in
theorem bulkPoissonPathWindowPositionQuarterRootRate_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPoissonPathWindowPositionQuarterRootRate := by
  intro δ hδ hδ' W L hW hL hN hScale P hSizes R hR
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,b,hb,D,hD,M,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨K,hK,hDensity⟩ := exists_shortOpenPath_unfoldedDensity_sqrtRate hδ hδ' hc hC hb
    (fun W hW z hz ↦ hLower W (Nat.succ_le_iff.mpr hW) z hz)
    hUpper W L hW hL hN hScale hR.le
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  let β (n : ℕ) := poissonBandwidthRatio (W n) (N n)
  let η (n : ℕ) := K*Real.sqrt (β n)
  let t (n : ℕ) := Real.sqrt ((N n:ℝ)*c)
  let V := Real.pi*R^2
  let area := V/c
  let H := 4*(C*area)^2+4*D*area*Real.sqrt (R/Real.sqrt c)+3*K*V
  have hV : 0≤V := by unfold V; positivity
  have hArea : 0≤area := div_nonneg hV hc.le
  have hEta : Tendsto η atTop (𝓝 0) := by
    have he : Tendsto (fun n ↦ Real.sqrt (β n)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto (0:ℝ)).comp hScale
    simpa only [Real.sqrt_zero,mul_zero] using he.const_mul K
  obtain ⟨ht,htTop,_⟩ := poisson_unfoldingScale hc W L (fun _ ↦ c) hW hL (fun _ ↦ le_rfl) hN hScale
  have hKTop : Tendsto k atTop atTop := poissonPathBlocks_tendsto_atTop hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [hDensity,hSizes,hN.eventually_ge_atTop 4,hLog.eventually_ge_atTop 1,
    hKTop.eventually_ge_atTop (max M 1),htTop.eventually_ge_atTop (8*R/δ),
    (tendsto_order.mp hScale).2 1 zero_lt_one,(tendsto_order.mp hEta).2 1 zero_lt_one] with
    n hDensityN hSize hN₄ hLog₁ hkLarge htLarge hβ₁ hη₁
  intro z hz B hB hBb hBR S hS s
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hkM : M≤k n := (le_max_left _ _).trans hkLarge
  have hk : 0<k n := (by decide : 0<1).trans_le ((le_max_right _ _).trans hkLarge)
  have hν := hLower (W n) (hW n) z hz
  have htS : t n≤s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg _))
  have hs : 0<s := (ht n).trans_le htS
  have hGeo : (‖(0:ℂ)‖+R)/s≤δ/8 := by
    simp only [norm_zero,zero_add]
    apply (div_le_iff₀ hs).mpr
    linarith only [(div_le_iff₀ hδ).mp (htLarge.trans htS)]
  have hBall : ball z (R/s)⊆bulk (δ/2) := by
    have he := unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans he
  have hη : 0≤η n := mul_nonneg hK (Real.sqrt_nonneg _)
  have hLeaf (l : (P n).Leaf) (u : ℂ) (hu : u∈B) :
      |(finiteOpenDensity (W n) ((P n).leafLength l) (z+u/(s:ℂ))).toReal/
        bulkMeanDensityLimit (W n) z-1|≤η n := by
    have hl : (P n).leafLength l≤L n := by
      have he := (P n).leafStart_add_leafLength_le l
      omega
    exact hDensityN ((P n).leafLength l) ((P n).leafLength_ge_of_minimumLength hSize.1 l) hl
      z hz u (ball_subset_closedBall (hBR hu))
  have h := (P n).abs_unfoldedRingLeafWindowConfigurationLaw_sub_windowPoisson_le
    hc hC hD hOpen hHits hW₀ hL₀ hkM hk hSize.1 hSize.2 hν hR hB hBb hBR hη hη₁.le
    hBall hLeaf S hS
  refine h.trans ?_
  let q := (W n:ℝ)*(k n:ℝ)/(N n:ℝ)
  let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*(N n:ℝ))))
  let γ := Real.sqrt (Real.sqrt (β n))
  have hβ : 0≤β n := poissonBandwidthRatio_nonneg (W n) ((by decide : 1≤4).trans hN₄)
  obtain ⟨hβγ,hsγ,_⟩ := roots_le_quarterRoot hβ hβ₁.le
  obtain ⟨_,hq,hχ,_⟩ := poissonPathErrors_le_bandwidthRatio (a:=1) zero_le_one hc hR.le (hW n) hN₄ hLog₁
  have hVolB : volume.real B≤V := by
    refine (measureReal_mono hBR measure_ball_lt_top.ne).trans_eq ?_
    unfold V
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have h1 : 2*(C*area)^2*q ≤ 2*(C*area)^2*(2*γ) :=
    mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hβγ (by norm_num))) (by positivity)
  have h2 : 2*D*area*χ ≤ 2*D*area*(2*Real.sqrt (R/Real.sqrt c)*γ) :=
    mul_le_mul_of_nonneg_left hχ (by positivity)
  have h3 : 3*η n*volume.real B ≤ 3*(K*γ)*V :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsγ hK) (by norm_num))
      hVolB measureReal_nonneg (by positivity)
  change 2*(C*area)^2*q+2*D*area*χ+3*η n*volume.real B ≤ H*(β n)^(1/4:ℝ)
  rw [← sqrt_sqrt_eq_rpow_quarter hβ]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by unfold H; ring)

end NHBandPoisson
