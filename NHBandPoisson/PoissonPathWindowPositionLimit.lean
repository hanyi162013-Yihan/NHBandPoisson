module

public import NHBandPoisson.CutPathWindowPoissonBound
public import NHBandPoisson.ShortOpenPathUnfoldedDensity
public import NHBandPoisson.UnitPoissonWindowRestriction

/-! The cut paths converge in total variation as full point
configurations inside a bounded Borel window. The unfolded locations
remain part of the configuration. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson

/-- Partitions attaining the length conditions of the cut-path limit
exist throughout the bandwidth regime of Theorem 1.4. -/
theorem exists_poissonPathLengthControlledPartition (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    ∃ P : ∀ n,OpenPathPartition (L n), ∀ᶠ n in atTop,
      (P n).minimumLength (poissonPathBlocks (W n*L n)) ∧
      ∀ l : (P n).Leaf,(P n).leafLength l≤2*poissonPathBlocks (W n*L n) := by
  classical
  let k (n : ℕ) := poissonPathBlocks (W n*L n)
  let P (n : ℕ) : OpenPathPartition (L n) :=
    if hn : 0<k n ∧ k n≤L n then (OpenPathPartition.exists_lengthControlledPartition hn.1 hn.2).choose
    else .single (L n)
  obtain ⟨_,_,_,hSizes⟩ := poissonCollarBlocks_scale (a:=1) zero_lt_one W L hW hL hN hScale
  refine ⟨P,?_⟩
  filter_upwards [hSizes] with n hn
  obtain ⟨hk,_,hkL,_⟩ := hn
  have hBounds := (OpenPathPartition.exists_lengthControlledPartition hk hkL).choose_spec
  change (P n).minimumLength (k n) ∧ ∀ l : (P n).Leaf,(P n).leafLength l≤2*k n
  unfold P
  rw [dite_eq_left (show 0<k n ∧ k n≤L n from ⟨hk,hkL⟩)]
  exact ⟨hBounds.1,fun l ↦ (hBounds.2.1 l).le⟩

def BulkPoissonPathWindowPositionVariationLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ P : ∀ n,OpenPathPartition (L n),
      (∀ᶠ n in atTop,
        (P n).minimumLength (poissonPathBlocks (W n*L n)) ∧
        ∀ l : (P n).Leaf,(P n).leafLength l≤2*poissonPathBlocks (W n*L n)) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,∀ ε>0,
        ∀ᶠ n in atTop,∀ z∈bulk δ,∀ S : Set PlanarVagueMeasure,MeasurableSet S →
          let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
          |((matrixLaw (W n) (L n)).map ((P n).unfoldedRingLeafWindowConfiguration s z B)).real S-
            (windowLaw B hBb:Measure PlanarVagueMeasure).real S|<ε

set_option maxHeartbeats 1900000 in
theorem bulkPoissonPathWindowPositionVariationLimit_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPoissonPathWindowPositionVariationLimit := by
  intro δ hδ hδ' W L hW hL hN hScale P hSizes B hB hBb ε hε
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,b,hb,D,hD,M,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  let V := volume.real B
  let η := min (1/2) (ε/(12*(V+1)))
  have hV : 0≤V := measureReal_nonneg
  have hDenom : 0<12*(V+1) := by positivity
  have hη : 0<η := lt_min (by norm_num) (div_pos hε hDenom)
  have hη₁ : η≤1 := (min_le_left _ _).trans (by norm_num)
  have hVolumeError : 3*η*V<ε/2 := by
    calc
      _≤3*(ε/(12*(V+1)))*V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hV
      _=ε*V/(4*(V+1)) := by
        field_simp [show V+1≠0 by positivity]
        ring
      _<_ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hV,hε,mul_nonneg hε.le hV])
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  let t (n : ℕ) := Real.sqrt ((N n:ℝ)*c)
  let q (n : ℕ) := (W n:ℝ)*(k n:ℝ)/(N n:ℝ)
  let χ (n : ℕ) := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q n)*Real.log (2*(N n:ℝ))))
  let area := Real.pi*R^2/c
  let E (n : ℕ) := 2*(C*area)^2*q n+2*D*area*χ n
  have hK := poissonPathBlocks_tendsto_atTop hW hL hN hScale
  obtain ⟨ht,htTop,_⟩ := poisson_unfoldingScale hc W L (fun _ ↦ c) hW hL (fun _ ↦ le_rfl) hN hScale
  obtain ⟨hq,hχ₀⟩ := poissonBoxErrorScale N W hN hScale
  have hχ : Tendsto χ atTop (𝓝 0) := by
    have he : Tendsto (fun n ↦ (R/Real.sqrt c)*(Real.sqrt (2*q n)*Real.log (2*(N n:ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hχ₀.const_mul (R/Real.sqrt c)
    have h := (Real.continuous_sqrt.tendsto (0:ℝ)).comp he
    change Tendsto χ atTop (𝓝 (Real.sqrt 0)) at h
    simpa only [Real.sqrt_zero] using h
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hq.const_mul (2*(C*area)^2)).add (hχ.const_mul (2*D*area))
  have hDensity := eventually_shortOpenPath_unfoldedDensity_close hδ hδ' hc hC hb
    (fun W hW z hz ↦ hLower W (Nat.succ_le_iff.mpr hW) z hz)
    hUpper W L hW hL hN hScale hR.le hη
  filter_upwards [(tendsto_order.mp hE).2 (ε/2) (by positivity),hSizes,
    hK.eventually_ge_atTop (max M 1),htTop.eventually_ge_atTop (8*R/δ),hDensity] with n hEn hSize hK₁ htLarge hρ
  intro z hz S hS s
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N n:ℝ) := by
    change (0:ℝ)<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hk : 0<k n := (by decide : 0<1).trans_le ((le_max_right M 1).trans hK₁)
  have hM : M≤k n := (le_max_left _ _).trans hK₁
  have hν := hLower (W n) (hW n) z hz
  have htS : t n≤s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν hN₀.le)
  have hs : 0<s := (ht n).trans_le htS
  have hGeo : (‖(0:ℂ)‖+R)/s≤δ/8 := by
    simp only [norm_zero,zero_add]
    apply (div_le_iff₀ hs).mpr
    linarith [(div_le_iff₀ hδ).mp (htLarge.trans htS)]
  have hBall : ball z (R/s)⊆bulk (δ/2) := by
    have he := unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans he
  have hDensityLeaf (l : (P n).Leaf) (u : ℂ) (hu : u∈B) :
      |(finiteOpenDensity (W n) ((P n).leafLength l) (z+u/(s:ℂ))).toReal/
        bulkMeanDensityLimit (W n) z-1|≤η := by
    have hl : (P n).leafLength l≤L n := by
      have he := (P n).leafStart_add_leafLength_le l
      omega
    exact (hρ ((P n).leafLength l) ((P n).leafLength_ge_of_minimumLength hSize.1 l) hl
      z hz u (ball_subset_closedBall (hBR hu))).le
  have h := (P n).abs_unfoldedRingLeafWindowConfigurationLaw_sub_windowPoisson_le
    hc hC hD hOpen hHits hW₀ hL₀ hM hk hSize.1 hSize.2 hν hR hB hBb hBR hη.le hη₁
    hBall hDensityLeaf S hS
  exact h.trans_lt (by change E n+3*η*V<ε; linarith only [hEn,hVolumeError])

end NHBandPoisson
