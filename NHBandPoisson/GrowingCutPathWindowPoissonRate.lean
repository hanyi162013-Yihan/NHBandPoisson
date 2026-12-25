module

public import NHBandPoisson.CutPathWindowPoissonQuarterRootRate
public import NHBandPoisson.PoissonGrowingWindowScale

/-! Total variation of the independent cut-path configurations
in observation windows whose unfolded radii can grow. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson

def BulkGrowingCutPathWindowPositionRate : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ P : ∀ n,OpenPathPartition (L n),
      (∀ᶠ n in atTop,
        (P n).minimumLength (poissonPathBlocks (W n*L n)) ∧
        ∀ l : (P n).Leaf,(P n).leafLength l≤2*poissonPathBlocks (W n*L n)) →
      ∃ H>0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) R≤a →
        ∀ z∈bulk δ,∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,B⊆ball 0 R →
          ∀ S : Set PlanarVagueMeasure,MeasurableSet S →
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            |((matrixLaw (W n) (L n)).map ((P n).unfoldedRingLeafWindowConfiguration s z B)).real S-
              (windowLaw B hBb:Measure PlanarVagueMeasure).real S|≤
              H*poissonObservationErrorScale (W n) (W n*L n) R

set_option maxHeartbeats 2100000 in
theorem bulkGrowingCutPathWindowPositionRate_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkGrowingCutPathWindowPositionRate := by
  intro δ hδ hδ' W L hW hL hN hScale P hSizes
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,b,hb,D,hD,M,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨K,hK,hρ⟩ := exists_shortOpenPath_unfoldedDensity_sqrtRate_uniform_radius hδ hδ' hc hC hb
    (fun W hW z hz ↦ hLower W (Nat.succ_le_iff.mpr hW) z hz) hUpper W L hW hL hN hScale
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  let q (n : ℕ) := (W n:ℝ)*(k n:ℝ)/(N n:ℝ)
  let β (n : ℕ) := poissonBandwidthRatio (W n) (N n)
  let G := Real.sqrt (2/c)
  let J := Real.sqrt (1/Real.sqrt c)
  let V := Real.pi/c
  let H := 1+4*(C*V)^2+4*D*V*J+3*K*Real.pi
  let a := min 1 (min (δ/(16*(1+G))) (1/(1+K)))
  have hG : 0≤G := Real.sqrt_nonneg _
  have hJ : 0≤J := Real.sqrt_nonneg _
  have hV : 0≤V := by unfold V; positivity
  have hH : 0<H := by unfold H; positivity
  have ha : 0<a := by unfold a; exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hKTop : Tendsto k atTop atTop := poissonPathBlocks_tendsto_atTop hW hL hN hScale
  refine ⟨H,hH,a,ha,?_⟩
  filter_upwards [hρ,hSizes,hN.eventually_ge_atTop 4,hLog.eventually_ge_atTop 1,
    hKTop.eventually_ge_atTop (max M 1)] with n hρN hSize hN₄ hLog₁ hkLarge
  intro R hR hSmall z hz B hB hBb hBR S hS s
  let θ := poissonObservationErrorScale (W n) (N n) R
  let η := K*(1+R)*Real.sqrt (β n)
  let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q n)*Real.log (2*(N n:ℝ))))
  let area := Real.pi*R^2/c
  have hθ₀ : 0≤θ := poissonObservationErrorScale_nonneg (W n) (N n) hR.le
  have hθ₁ : θ≤1 := hSmall.trans (min_le_left _ _)
  have hθg : θ≤δ/(16*(1+G)) :=
    hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθd : θ≤1/(1+K) :=
    hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hGeom,hηbound,hFirst,hSecond,hIntensity⟩ :=
    poissonGrowingWindow_errors_le_observationScale hc hR.le (hW n) hN₄ hLog₁ hθ₁
  have hGeo : R*Real.sqrt (q n/c)≤δ/16 := by
    refine hGeom.trans ?_
    calc
      G*θ≤(1+G)*θ := mul_le_mul_of_nonneg_right (by linarith) hθ₀
      _≤(1+G)*(δ/(16*(1+G))) := mul_le_mul_of_nonneg_left hθg (by positivity)
      _=_ := by field_simp [show 1+G≠0 by positivity]
  have hη₀ : 0≤η := by unfold η; positivity
  have hη₁ : η≤1 := by
    calc
      η=K*((1+R)*Real.sqrt (β n)) := by unfold η; ring
      _≤K*θ := mul_le_mul_of_nonneg_left hηbound hK
      _≤(1+K)*θ := mul_le_mul_of_nonneg_right (by linarith) hθ₀
      _≤(1+K)*(1/(1+K)) := mul_le_mul_of_nonneg_left hθd (by positivity)
      _=_ := by field_simp [show 1+K≠0 by positivity]
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N n:ℝ) := by exact_mod_cast (show 0<N n from Nat.mul_pos hW₀ hL₀)
  have hkM : M≤k n := (le_max_left _ _).trans hkLarge
  have hk : 0<k n := (by decide : 0<1).trans_le ((le_max_right _ _).trans hkLarge)
  have hν := hLower (W n) (hW n) z hz
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le hν))
  have hRoot : 1≤Real.sqrt ((W n*k n:ℕ):ℝ) := Real.one_le_sqrt.mpr
    (by exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW₀ hk))
  have hRsmall : R/s≤δ/16 := by
    calc
      _=R*(1/s) := by ring
      _≤R*(Real.sqrt ((W n*k n:ℕ):ℝ)/s) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRoot hs.le) hR.le
      _≤R*Real.sqrt (q n/c) := mul_le_mul_of_nonneg_left
        (sqrt_referenceSize_div_unfoldingScale_le hW₀ hL₀ (k n) hc hν) hR.le
      _≤_ := hGeo
  have hBall : ball z (R/s)⊆bulk (δ/2) := by
    have h : (‖(0:ℂ)‖+R)/s≤δ/8 := by simp only [norm_zero,zero_add]; linarith only [hRsmall,hδ]
    have he := unfolded_closedBall_subset_bulk hδ hδ'.le hs hz h
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans he
  have hLeaf (l : (P n).Leaf) (u : ℂ) (hu : u∈B) :
      |(finiteOpenDensity (W n) ((P n).leafLength l) (z+u/(s:ℂ))).toReal/
        bulkMeanDensityLimit (W n) z-1|≤η := by
    have hl : (P n).leafLength l≤L n := by
      have he := (P n).leafStart_add_leafLength_le l
      omega
    exact hρN R hR.le hGeo ((P n).leafLength l) ((P n).leafLength_ge_of_minimumLength hSize.1 l)
      hl z hz u (ball_subset_closedBall (hBR hu))
  have he := (P n).abs_unfoldedRingLeafWindowConfigurationLaw_sub_windowPoisson_le
    hc hC hD hOpen hHits hW₀ hL₀ hkM hk hSize.1 hSize.2 hν hR hB hBb hBR hη₀ hη₁
    hBall hLeaf S hS
  have hVolume : volume.real B≤Real.pi*R^2 := by
    refine (measureReal_mono hBR measure_ball_lt_top.ne).trans_eq ?_
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  refine he.trans ?_
  change 2*(C*area)^2*q n+2*D*area*χ+3*η*volume.real B≤H*θ
  calc
    _≤2*(C*area)^2*q n+2*D*area*χ+3*η*(Real.pi*R^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hVolume (by positivity))
    _=(2*(C*V)^2)*(R^4*q n)+(2*D*V)*(R^2*χ)+
        (3*K*Real.pi)*(R^2*(1+R)*Real.sqrt (β n)) := by
      unfold area V η
      ring
    _≤(2*(C*V)^2)*(2*θ)+(2*D*V)*(2*J*θ)+(3*K*Real.pi)*θ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hFirst (by positivity))
        (mul_le_mul_of_nonneg_left hSecond (by positivity)))
        (mul_le_mul_of_nonneg_left hIntensity (by positivity))
    _≤_ := by unfold H; nlinarith only [hθ₀]

def BulkGrowingCutPathWindowPositionLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ P : ∀ n,OpenPathPartition (L n),
      (∀ᶠ n in atTop,
        (P n).minimumLength (poissonPathBlocks (W n*L n)) ∧
        ∀ l : (P n).Leaf,(P n).leafLength l≤2*poissonPathBlocks (W n*L n)) →
      ∀ R : ℕ→ℝ,(∀ n,0<R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0) →
        ∀ ε>0,∀ᶠ n in atTop,∀ z∈bulk δ,
          ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,B⊆ball 0 (R n) →
            ∀ S : Set PlanarVagueMeasure,MeasurableSet S →
              let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
              |((matrixLaw (W n) (L n)).map ((P n).unfoldedRingLeafWindowConfiguration s z B)).real S-
                (windowLaw B hBb:Measure PlanarVagueMeasure).real S|<ε

theorem bulkGrowingCutPathWindowPositionLimit_of_rate (h : BulkGrowingCutPathWindowPositionRate) :
    BulkGrowingCutPathWindowPositionLimit := by
  intro δ hδ hδ' W L hW hL hN hScale P hSizes R hR hGrowth ε hε
  obtain ⟨H,_,a,ha,hRate⟩ := h δ hδ hδ' W L hW hL hN hScale P hSizes
  have hError : Tendsto (fun n ↦ H*poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hGrowth.const_mul H
  filter_upwards [hRate,(tendsto_order.mp hGrowth).2 a ha,(tendsto_order.mp hError).2 ε hε] with
    n hn hSmall hεn
  intro z hz B hB hBb hBR S hS
  exact (hn (R n) (hR n) hSmall.le z hz B hB hBb hBR S hS).trans_lt hεn

end NHBandPoisson
