module

public import NHBandPoisson.CrossoverBulkPositiveReferenceReadout
public import NHBandPoisson.CrossoverBulkQuadraticTraceLimit

/-! The complete positive quadratic coefficient converges in mean
on the pinned Gaussian reference for every moving bulk energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "I" => (F×F)
local notation "A" => (Fin 3×I)

private theorem continuous_crossoverBulkPositiveTraceWeight (c : Fin 9) :
    Continuous (fun a ↦ crossoverBulkPositiveTraceWeight a c) := by
  fin_cases c <;> simp [crossoverBulkPositiveTraceWeight,crossoverBulkTermScalar,crossoverBulkFlatRightScalar] <;> fun_prop

set_option maxHeartbeats 9500000 in
theorem exists_tendsto_integral_norm_crossoverBulkPhysicalPositiveTrace_gaussianReference
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let μ (n : ℕ) := Measure.pi (fun _ : J[l n]×I ↦ gaussianReal 0 1)
    let w (n : ℕ) := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight (‖a n‖^2) (l n+1))
    ∃ C : ℂ,
      (∀ᶠ n in atTop,Integrable (fun z ↦ crossoverBulkPhysicalPositiveTrace (a n)
        (crossoverBulkPositiveGaussianReference (w n) (W n) z)) (μ n)) ∧
      Tendsto (fun n ↦ ∫ z,‖crossoverBulkPhysicalPositiveTrace (a n)
        (crossoverBulkPositiveGaussianReference (w n) (W n) z)-C‖ ∂μ n) atTop (𝓝 0) := by
  intro μ w
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : J[l n]×I ↦ gaussianReal 0 1))
  let q (n : ℕ) := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hq₀ : 0≤q₀ := sq_nonneg _
  have hq₀' : q₀≤1-δ := by unfold q₀; linarith only [hA]
  have hBulk' : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ :=
    hBulk.mono fun n hn ↦ ⟨sq_nonneg _,by unfold q; linarith only [hn]⟩
  let X (n : ℕ) (z : J[l n]×I→ℝ) := crossoverBulkPositiveGaussianReference (w n) (W n) z
  let Q (c : Fin 9) (n : ℕ) (z : J[l n]×I→ℝ) := crossoverBulkPositiveTraceSingleReadout (a n) (X n z) c
  let P (c d : Fin 9) (n : ℕ) (j : J[l n]) (z : J[l n]×I→ℝ) :=
    crossoverBulkPositiveTracePairReadout (a n) (X n z) c d j
  let U (c : Fin 9) := crossoverBulkPositiveQuadraticCoordinateReadout (k:=k) c
  let V (c d : Fin 9) := crossoverBulkPositivePairCoordinateReadout (k:=k) c d
  let b (a : ℂ) (c : Fin 9) := ((k:ℂ)+1)*crossoverBulkPositiveTraceWeight a c
  let p (a : ℂ) (c d : Fin 9) := b a c*crossoverBulkPositiveTraceWeight a d
  have hb (c : Fin 9) : Continuous (fun z ↦ b z c) :=
    (continuous_crossoverBulkPositiveTraceWeight c).const_mul _
  have hp (c d : Fin 9) : Continuous (fun z ↦ p z c d) :=
    (hb c).mul (continuous_crossoverBulkPositiveTraceWeight d)
  let Q₀ (c : Fin 9) := b a₀ c*crossoverBulkPositiveBilinearCoordinateLagMean (U c) q₀ τ 0
  let P₀ (c d : Fin 9) (j : ℤ) := p a₀ c d*crossoverBulkPositiveBilinearCoordinateLagMean (V c d) q₀ τ j
  have hWb : ∀ᶠ n in atTop,1≤W n := hW.eventually_ge_atTop 1
  have hQEq (n : ℕ) (hw : 0<W n) (c : Fin 9) (z : J[l n]×I→ℝ) :
      Q c n z=b (a n) c*crossoverBulkPositiveBilinearCoordinateLag (U c) (w n) (W n) 0 z :=
    crossoverBulkPositiveTraceSingleReadout_gaussianReference_eq (a n) (w n) hw z c
  have hPEq (n : ℕ) (hw : 0<W n) (c d : Fin 9) (j : J[l n]) (z : J[l n]×I→ℝ) :
      P c d n j z=p (a n) c d*crossoverBulkPositiveBilinearCoordinateLag (V c d) (w n) (W n) j z :=
    crossoverBulkPositiveTracePairReadout_gaussianReference_eq (a n) (w n) hw z c d j
  let A₀ := 24/δ^2
  let E := |τ|+1
  have hBound : ∀ᶠ n in atTop,(∑ j ∈ Finset.range (l n+1),|w n j|)≤A₀ ∧ ((l n+1:ℕ):ℝ)/W n≤E := by
    have hE : τ<E := (le_abs_self _).trans_lt (lt_add_one _)
    filter_upwards [hBulk',hτ.eventually_le_const hE] with n hqn hEn
    refine ⟨?_,hEn⟩
    refine (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) _).trans ?_
    have h' := sum_abs_crossoverScalarARWeight_tail_le hqn.1 hδ hδ₁ hqn.2
      (Nat.succ_pos (l n)) (Nat.zero_le (l n+1))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at h'
    change 2*(∑ j ∈ Finset.range (l n+1),|crossoverScalarARWeight (q n) (l n+1) j|)≤_
    exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ)≤2)).trans_eq (by unfold A₀; ring)
  let D := Real.sqrt (E*crossoverCyclicMonomialVarianceBound 2*A₀^4)+E*A₀^2
  let E₀ := |τ| * |crossoverScalarInfiniteVariance q₀|
  let c (u v : Fin 9) :=
    (∑ p₁ : A×A,‖V u v (Pi.single p₁.1 1) (Pi.single p₁.2 1)‖)
  let C := ∑ uv : Fin 9×Fin 9,(‖p a₀ uv.1 uv.2‖+1)*c uv.1 uv.2*(D+E₀)
  have hD : 0≤D := by unfold D E; positivity
  have hE₀ : 0≤E₀ := by unfold E₀; positivity
  have hc (u v : Fin 9) : 0≤c u v := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hC : 0≤C := Finset.sum_nonneg fun uv _ ↦
    mul_nonneg (mul_nonneg (by positivity) (hc _ _)) (add_nonneg hD hE₀)
  have hCD (u v : Fin 9) : (‖p a₀ u v‖+1)*c u v*(D+E₀)≤C := by
    exact Finset.single_le_sum (f:=fun uv : Fin 9×Fin 9 ↦
      (‖p a₀ uv.1 uv.2‖+1)*c uv.1 uv.2*(D+E₀)) (fun uv _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hc _ _)) (add_nonneg hD hE₀)) (Finset.mem_univ (u,v))
  have hPb : ∀ᶠ n in atTop,∀ u v,‖p (a n) u v‖≤‖p a₀ u v‖+1 := by
    have h := (eventually_all_finset (Finset.univ : Finset (Fin 9×Fin 9))).mpr
      (fun uv _ ↦ ((hp uv.1 uv.2).continuousAt.tendsto.comp ha).norm.eventually_le_const (lt_add_one _))
    filter_upwards [h] with n hn u v
    exact hn (u,v) (Finset.mem_univ _)
  have hPI : ∀ᶠ n in atTop,∀ u v j,
      Integrable (P u v n j) (μ n) ∧ (∫ z,‖P u v n j z‖ ∂μ n)≤C := by
    filter_upwards [hWb,hBound,hPb] with n hWn hn hp' u v j
    have hw := zero_lt_one.trans_le hWn
    have h := integrable_and_integral_norm_crossoverBulkPositiveBilinearCoordinateLag_le (V u v) (w n)
      hWn hn.1 hn.2 j
    change Integrable (fun z ↦ P u v n j z) (μ n) ∧ _
    simp only [hPEq n hw]
    refine ⟨h.1.const_mul _,?_⟩
    rw [show (∫ z,‖p (a n) u v*crossoverBulkPositiveBilinearCoordinateLag (V u v) (w n) (W n) j z‖ ∂μ n)=
      ‖p (a n) u v‖*(∫ z,‖crossoverBulkPositiveBilinearCoordinateLag (V u v) (w n) (W n) j z‖ ∂μ n) by
        simp only [norm_mul,integral_const_mul]]
    exact (mul_le_mul (hp' u v) (h.2.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE₀) (hc _ _)))
      (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).trans
        (by rw [← mul_assoc]; exact hCD u v)
  have hP₀ (u v : Fin 9) (j : ℤ) : ‖P₀ u v j‖≤C := by
    obtain ⟨_,hAR,_,_⟩ := crossoverScalarAR_coefficients hq₀ hδ hδ₁ hq₀'
    have h := norm_crossoverBulkPositiveBilinearCoordinateLagMean_le (V u v)
      (τ:=τ) (hAR.trans (by linarith)) j
    rw [show ‖P₀ u v j‖=‖p a₀ u v‖*‖crossoverBulkPositiveBilinearCoordinateLagMean (V u v) q₀ τ j‖
      from norm_mul _ _]
    exact (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) (hc _ _)))
      (norm_nonneg _) (by positivity)).trans (by rw [← mul_assoc]; exact hCD u v)
  have hQI : ∀ᶠ n in atTop,∀ u,Integrable (Q u n) (μ n) := by
    filter_upwards [hWb,hBound] with n hWn hn u
    have h := integrable_and_integral_norm_crossoverBulkPositiveBilinearCoordinateLag_le (U u) (w n)
      hWn hn.1 hn.2 0
    exact (h.1.const_mul (b (a n) u)).congr (ae_of_all _ fun z ↦ (hQEq n (zero_lt_one.trans_le hWn) u z).symm)
  have hQ (u : Fin 9) : Tendsto (fun n ↦ ∫ z,‖Q u n z-Q₀ u‖ ∂μ n) atTop (𝓝 0) := by
    have h := tendsto_integral_norm_crossoverBulkPositiveBilinearCoordinateLag hδ hδ₁ hq₀ hq₀'
      q W hq hW hBulk' l hl hτ (U u) 0
    have hI := (hWb.and hBound).mono fun n hn ↦
      (integrable_and_integral_norm_crossoverBulkPositiveBilinearCoordinateLag_le
        (U u) (w n) hn.1 hn.2.1 hn.2.2 0).1
    have h' := tendsto_integral_norm_const_mul_sub_of_eventually_integrable μ _ (fun n ↦ b (a n) u)
      _ (b a₀ u) hI ((hb u).continuousAt.tendsto.comp ha) (by simpa only [Int.cast_zero] using h)
    refine h'.congr' ?_
    filter_upwards [hWb] with n hn
    simp only [hQEq n (zero_lt_one.trans_le hn),Q₀]
  have hP (u v : Fin 9) (j : ℤ) :
      Tendsto (fun n ↦ ∫ z,‖P u v n (Int.cast j) z-P₀ u v j‖ ∂μ n) atTop (𝓝 0) := by
    have h := tendsto_integral_norm_crossoverBulkPositiveBilinearCoordinateLag hδ hδ₁ hq₀ hq₀'
      q W hq hW hBulk' l hl hτ (V u v) j
    have hI := (hWb.and hBound).mono fun n hn ↦
      (integrable_and_integral_norm_crossoverBulkPositiveBilinearCoordinateLag_le
        (V u v) (w n) hn.1 hn.2.1 hn.2.2 (Int.cast j)).1
    have h' := tendsto_integral_norm_const_mul_sub_of_eventually_integrable μ _ (fun n ↦ p (a n) u v)
      _ (p a₀ u v) hI ((hp u v).continuousAt.tendsto.comp ha) h
    refine h'.congr' ?_
    filter_upwards [hWb] with n hn
    simp only [hPEq n (zero_lt_one.trans_le hn),P₀]
  let C₀ := (∑ u,crossoverRankOneInfiniteSingleTraceCoefficient a₀ u*Q₀ u)-
    (∑ u,∑ v,∑' j,crossoverRankOneInfiniteRegularTraceLagCoefficient a₀ u v j*P₀ u v j)/2
  have h := tendsto_integral_norm_crossoverBulkQuadraticTrace_sub_of_eventually_integrable
    μ hδ hδ₁ a a₀ ha hA hBulk l hl Q P Q₀ P₀ hQI (hPI.mono fun _ hn u v j ↦ (hn u v j).1)
      hQ hP hC (hPI.mono fun _ hn u v j ↦ (hn u v j).2) hP₀
  have hI : ∀ᶠ n in atTop,Integrable (fun z ↦ crossoverBulkPhysicalPositiveTrace (a n) (X n z)) (μ n) := by
    filter_upwards [hBulk,hQI,hPI] with n hn hQn hPn
    have hInv := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
    simp only [crossoverBulkPhysicalPositiveTrace_eq_traceLag (a n) hInv]
    exact (integrable_finsetSum _ fun c _ ↦ (hQn c).const_mul _).sub
      ((integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
        integrable_finsetSum _ fun j _ ↦ (hPn c d j).1.const_mul _).div_const _)
  refine ⟨C₀,hI,h.congr' ?_⟩
  filter_upwards [hBulk] with n hn
  have hInv := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ congrArg (fun y : ℂ ↦ ‖y-C₀‖)
    (crossoverBulkPhysicalPositiveTrace_eq_traceLag (a n) hInv (X n x)).symm

end NHBandPoisson
