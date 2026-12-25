module

public import NHBandPoisson.PinnedRingGibbsQuadraticComparison
public import NHBandPoisson.QuadraticRingBridgePathLimit
public import NHBandPoisson.ObservationTotalVariationLimit

/-! The quadratic Brownian bridge limit transfers to the nonlinear
ring Gibbs reference law when the score-cube comparison error vanishes. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set WithLp
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

def ringIncrementPathReadout (ℓ : ℕ) (c : ℝ) (y : RingIncrements ℓ) : C(unitInterval, ℝ) :=
  quadraticRingInterpolatedPath ℓ c (WithLp.toLp 2 y.val)

theorem continuous_ringIncrementPathReadout (ℓ : ℕ) (c : ℝ) :
    Continuous (ringIncrementPathReadout ℓ c) :=
  (quadraticRingInterpolatedPath ℓ c).continuous.comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ℓ ↦ ℝ)).symm.continuous.comp continuous_subtype_val)

theorem quadraticRingGaussianIncrementLaw_map_path (q W : ℝ) (k : ℕ) :
    (quadraticRingGaussianIncrementLaw q W k).map
        (ringIncrementPathReadout (k+1) (Real.sqrt (W/((k+1:ℕ):ℝ)))) =
      quadraticRingInterpolatedPathLaw q W (k+1) := by
  let μ := quadraticRingReferenceGaussian q W (k+1)
  let F := Prod.fst ∘ (addRingMeanEquiv k).symm
  let c := Real.sqrt (W/((k+1:ℕ):ℝ))
  let T := ringIncrementPathReadout (k+1) c
  have hF : Measurable F := measurable_fst.comp (addRingMeanEquiv k).symm.continuous.measurable
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (μ.map F).map T = μ.map (quadraticRingInterpolatedPath (k+1) c)
  rw [Measure.map_map hT hF]
  congr 1
  funext x
  ext t
  change quadraticRingInterpolatedPath (k+1) c (WithLp.toLp 2 (F x).val) t =
    quadraticRingInterpolatedPath (k+1) c x t
  rw [quadraticRingInterpolatedPath_apply,quadraticRingInterpolatedPath_apply,
    show F x = ⟨quadraticRingCenteredIncrement x,sum_quadraticRingCenteredIncrement x⟩ from
      addRingMeanEquiv_symm_fst k x]
  simp only [quadraticRingCenteredIncrement,sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sum_quadraticRingCenteredPrefixWeight _ t.property,mul_zero,sub_zero]

set_option maxHeartbeats 6800000 in
theorem tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero {q δ L : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (W u : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hgap : ∀ n, L < W n/2) (hu : ∀ n, 0 ≤ u n)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L*∑ i, |y.val i-z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight q (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hCubic : Tendsto (fun n ↦ W n*((k n+1:ℕ):ℝ)*(gibbsIncrementRadius δ (W n) L (u n))^3)
      atTop (𝓝 0))
    (hLinear : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*gibbsIncrementRadius δ (W n) L (u n))
      atTop (𝓝 0))
    (hTail : Tendsto (fun n ↦ 2*((k n+1:ℕ):ℝ)*Real.exp (-(u n))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n) : Measure (RingIncrements (k n+1)))
      (quadraticRingGaussianIncrementLaw q (W n) (k n) : Measure (RingIncrements (k n+1)))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hComparison⟩ := exists_tvDist_pinnedRingGibbsProbabilityLaw_le
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
  let d (n : ℕ) := C*W n*((k n+1:ℕ):ℝ)*(r n)^3+L*((k n+1:ℕ):ℝ)*r n
  let e (n : ℕ) := 2*((k n+1:ℕ):ℝ)*Real.exp (-(u n))
  have hR₀ (n : ℕ) : 0 ≤ r n := by
    unfold r gibbsIncrementRadius
    positivity [hW n, hu n]
  have hR : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero hR₀ _ hLinear
    intro n
    have hK : (1:ℝ) ≤ ((k n+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_left 1 (k n))
    exact le_mul_of_one_le_left (hR₀ n) hK
  have hD : Tendsto d atTop (𝓝 0) := by
    have h := (hCubic.const_mul C).add (hLinear.const_mul L)
    rw [mul_zero,mul_zero,zero_add] at h
    refine h.congr fun n ↦ ?_
    unfold d r
    ring
  have hB : Tendsto (fun n ↦ 2*(Real.exp (2*d n)/(1-e n)-1)+4*e n) atTop (𝓝 0) := by
    have hTwo : Tendsto (fun n ↦ 2*d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hD.const_mul 2
    have hExp := (Real.continuous_exp.tendsto 0).comp hTwo
    have hExp' : Tendsto (fun n ↦ Real.exp (2*d n)) atTop (𝓝 1) := by
      simpa only [mul_zero,Real.exp_zero,Function.comp_def] using hExp
    have hE : Tendsto e atTop (𝓝 0) := hTail
    have hDen : Tendsto (fun n ↦ 1-e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=1)).sub hE
    have h := (((hExp'.div hDen one_ne_zero).sub_const 1).const_mul 2).add (hE.const_mul 4)
    simpa only [Pi.div_apply,div_one,sub_self,mul_zero,zero_add] using h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hB
  filter_upwards [hR.eventually (Iio_mem_nhds zero_lt_one),hTail.eventually (Iio_mem_nhds zero_lt_one)]
    with n hr he
  have hEq : δ*r n = 1000*(2*L/W n+Real.sqrt (28*u n/W n)) := by
    unfold r gibbsIncrementRadius
    field_simp
  have hSmall : 2*(2*L/W n+Real.sqrt (28*u n/W n)) ≤ 1/4 := by
    have h := mul_le_mul hδ' hr.le (hR₀ n) zero_le_one
    nlinarith only [h,hEq]
  exact hComparison hq hδ hδ' hBulk (hW n) hL (hgap n) (hu n) hSmall
    (k n) (hk n) (hH n) (hLip n) (hFin n) hr.le he

theorem tendsto_ringIncrementPathReadout_of_totalVariation {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hK : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (P : ∀ n, ProbabilityMeasure (RingIncrements (k n+1)))
    (hTV : Tendsto (fun n ↦ tvDist (P n : Measure (RingIncrements (k n+1)))
      (quadraticRingGaussianIncrementLaw q (W n) (k n) : Measure (RingIncrements (k n+1)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) := by
  let T (n : ℕ) := ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))
  have hℓ : Tendsto (fun n ↦ k n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hQ := tendsto_quadraticRingInterpolatedPathLaw_bridge hq hq' (fun n ↦ k n+1)
    (fun n ↦ Nat.zero_lt_succ (k n)) hℓ W hW
  have hQ' : Tendsto (fun n ↦ (quadraticRingGaussianIncrementLaw q (W n) (k n)).map (T n))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) :=
    hQ.congr (fun n ↦ (quadraticRingGaussianIncrementLaw_map_path q (W n) (k n)).symm)
  exact tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero _ _ T
    (fun n ↦ (continuous_ringIncrementPathReadout _ _).measurable) hTV hQ'

theorem tendsto_pinnedRingGibbsInterpolatedPathLaw_bridge {q δ L : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (W u : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hgap : ∀ n, L < W n/2) (hu : ∀ n, 0 ≤ u n)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L*∑ i, |y.val i-z.val i|)
    (hCubic : Tendsto (fun n ↦ W n*((k n+1:ℕ):ℝ)*(gibbsIncrementRadius δ (W n) L (u n))^3)
      atTop (𝓝 0))
    (hLinear : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*gibbsIncrementRadius δ (W n) L (u n))
      atTop (𝓝 0))
    (hTail : Tendsto (fun n ↦ 2*((k n+1:ℕ):ℝ)*Real.exp (-(u n))) atTop (𝓝 0)) :
    let hq' : q < 1 := by linarith
    let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) hq hq'.le (hW n).le (hgap n) (hH n) (hLip n)
    Tendsto (fun n ↦ (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) := by
  intro hq' hFin
  have hTV := tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero hq hδ hδ' hBulk hL
    k hk W u hW hgap hu H hH hLip hFin hCubic hLinear hTail
  exact tendsto_ringIncrementPathReadout_of_totalVariation hq hq' k hK W hW _ hTV

end NHBandPoisson
