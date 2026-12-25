module

public import NHBandPoisson.CriticalRingPhysicalGridEndpointMoments
public import NHBandPoisson.CriticalRingPairedTangentMoments

/-! The same physical-grid diagonal works for all mixed absolute
moments of the forward and backward endpoint increments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

theorem abs_pow_mul_abs_pow_le_add_same_degree (x y : ℝ) (p q : ℕ) :
    |x|^p*|y|^q ≤ |x|^(p+q)+|y|^(p+q) := by
  rcases le_total |x| |y| with h | h
  · have he : |x|^p*|y|^q ≤ |y|^(p+q) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h p) (by positivity)
    exact he.trans (le_add_of_nonneg_left (by positivity))
  · have he : |x|^p*|y|^q ≤ |x|^(p+q) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h q) (by positivity)
    exact he.trans (le_add_of_nonneg_right (by positivity))

theorem exists_tendsto_ringWindowCriticalRingGridEndpointMixedMoments
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) :
    let P := (R.map ringPeriodicPath : Measure Profile)
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n ↦ (criticalRingZoomRadius (j n):ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(criticalRingZoomRadius (j n):ℝ)/(2:ℝ)^(j n)) atTop atTop ∧
      ∀ p q : ℕ,
        Tendsto (fun n ↦
          ∫ x, |criticalRingGridEndpointIncrement (k n+1) (j n) true x|^p*
            |criticalRingGridEndpointIncrement (k n+1) (j n) false x|^q
            ∂(ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
              Measure (Fin (k n+1) → ℝ))) atTop
          (𝓝 ((∫ f, |Real.sqrt ρ*Real.sqrt (3/2)*f 0|^(p+q) ∂P)*
            ((∫ z, |z|^p ∂gaussianReal 0 1)*(∫ z, |z|^q ∂gaussianReal 0 1)))) := by
  intro P
  obtain ⟨j,hj,hrj,hcells,_,hLaw⟩ := exists_ringWindowCriticalRingGridZoomLaw_diagonal_of_critical_weakLimit
    m k hk hK hWidth hρ hRatio r hr hr' hRadius left U hU hSub hCount hWeak
  refine ⟨j,hj,hrj,hcells,?_⟩
  intro p q
  obtain ⟨C,hC,_,_,hComp⟩ := exists_comparison_ringWindowScaledMassProbability_of_weakLimit
    m k hk hK hWidth hρ.le hRatio r hr hr' hRadius left U hU hSub hCount hWeak
  have hN : Integrable (fun f : Profile ↦ ‖f‖^(p+q)) P :=
    integrable_norm_pow_map_ringPeriodicPath R (p+q)
      (integrable_massProfile_moments_of_normalizedBridge_comparison (Real.sqrt_pos.mpr hρ)
       hC R (fun E hE ↦ (hComp E hE).1) (p+q)).1
  let Q := centeredCircleMassZoomLimitLaw (R.map ringPeriodicPath) (Real.sqrt ρ) 0
  let S := Q.map Prod.snd
  let F (w : Segment × Segment) := |w.1 1|^p*|w.2 1|^q
  have hF : Continuous F := (((continuous_eval_const (1:unitInterval)).comp continuous_fst).abs.fun_pow p).mul
    (((continuous_eval_const (1:unitInterval)).comp continuous_snd).abs.fun_pow q)
  have hF₀ (w : Segment × Segment) : 0 ≤ F w :=
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _)
  obtain ⟨hSI,hSIval⟩ := integrable_and_integral_centeredCircleMassZoomLimit_endpoint_abs_pow_mul
    (R.map ringPeriodicPath) (Real.sqrt ρ) 0 p q hN
  let L (n : ℕ) := k n+1
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨Nat.succ_ne_zero (k n)⟩
  let μ (n : ℕ) := (ringWindowPhysicalBlockMassProbability (m n+2) (L n) left (U n) : Measure (Fin (L n) → ℝ))
  let T (n : ℕ) := (ringWindowPhysicalBlockMassProbability (m n+2) (L n) left (U n)).map
    (criticalRingGridMassVectorZoom (L n) (j n))
  let E (n : ℕ) := criticalRingGridMassVectorZoom (L n) (j n)
  let X (n : ℕ) := criticalRingGridEndpointIncrement (L n) (j n) true
  let Y (n : ℕ) := criticalRingGridEndpointIncrement (L n) (j n) false
  let G (n i l : ℕ) (x : Fin (L n) → ℝ) := |X n x|^i*|Y n x|^l
  have hE (n : ℕ) : Measurable (E n) := (continuous_criticalRingGridMassVectorZoom _ _).measurable
  have hRead (n : ℕ) (x : Fin (L n) → ℝ) :
      ((E n x).1 1,(E n x).2 1) = (X n x,Y n x) :=
    criticalRingGridMassVectorZoom_endpoint (L n) (j n) x
  have hRead₁ (n : ℕ) (x : Fin (L n) → ℝ) : F (E n x) = G n p q x := by
    unfold F G
    have hPlus : (E n x).1 1 = X n x := congrArg Prod.fst (hRead n x)
    have hMinus : (E n x).2 1 = Y n x := congrArg Prod.snd (hRead n x)
    rw [hPlus,hMinus]
  have hRead₂ (n : ℕ) (x : Fin (L n) → ℝ) : (F (E n x))^2 = G n (2*p) (2*q) x := by
    rw [hRead₁]
    unfold G
    simp only [mul_pow,← pow_mul,mul_comm p,mul_comm q]
  have hX (n i : ℕ) : Integrable (fun x ↦ |X n x|^i) (μ n) :=
    integrable_criticalRingGridEndpointIncrement_abs_pow (m n+2) (L n) left (U n) (j n) i true
  have hY (n i : ℕ) : Integrable (fun x ↦ |Y n x|^i) (μ n) :=
    integrable_criticalRingGridEndpointIncrement_abs_pow (m n+2) (L n) left (U n) (j n) i false
  have hGi (n i l : ℕ) : Integrable (G n i l) (μ n) := by
    have hm : Continuous (G n i l) :=
      ((continuous_criticalRingGridEndpointIncrement _ _ true).abs.fun_pow i).mul
        ((continuous_criticalRingGridEndpointIncrement _ _ false).abs.fun_pow l)
    refine ((hX n (i+l)).add (hY n (i+l))).mono' hm.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _))]
    exact abs_pow_mul_abs_pow_le_add_same_degree _ _ _ _
  have hPI (n : ℕ) : Integrable F (T n : Measure (Segment × Segment)) :=
    (integrable_map_measure hF.measurable.aestronglyMeasurable (hE n).aemeasurable).mpr
      ((hGi n p q).congr (ae_of_all _ fun x ↦ (hRead₁ n x).symm))
  have hRatio' := (hRatio.eventually (Iio_mem_nhds (by linarith : ρ < ρ+1))).mono fun _ h ↦ h.le
  have hRadius' := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨M,_,hM⟩ := exists_eventually_integral_criticalRingGridEndpointIncrement_abs_pow_le
    m k hk hK hWidth (by positivity : 0 < ρ+1) (by norm_num : (0:ℝ) ≤ 1)
    hRatio' r hr hr' hRadius' U hU hSub hCount (2*p+2*q)
  have hSq : ∀ᶠ n in atTop, Integrable (fun w ↦ (F w)^2) (T n : Measure (Segment × Segment)) ∧
      (∫ w, (F w)^2 ∂(T n : Measure (Segment × Segment))) ≤ M+M := by
    filter_upwards [hM] with n hn
    have hI := (hGi n (2*p) (2*q)).congr (ae_of_all _ fun x ↦ (hRead₂ n x).symm)
    refine ⟨(integrable_map_measure (hF.fun_pow 2).measurable.aestronglyMeasurable
      (hE n).aemeasurable).mpr hI,?_⟩
    change (∫ w, (F w)^2 ∂(μ n).map (E n)) ≤ _
    rw [integral_map (hE n).aemeasurable (hF.fun_pow 2).measurable.aestronglyMeasurable]
    simp_rw [hRead₂]
    calc
      _ ≤ ∫ x, (|X n x|^(2*p+2*q)+|Y n x|^(2*p+2*q)) ∂μ n :=
        integral_mono (hGi n (2*p) (2*q)) ((hX n _).add (hY n _))
          (fun x ↦ abs_pow_mul_abs_pow_le_add_same_degree _ _ _ _)
      _ ≤ _ := by
        rw [integral_add (hX n _) (hY n _)]
        exact add_le_add (hn (j n) left true) (hn (j n) left false)
  have hResult := tendsto_integral_of_weakProbability_of_eventually_square_bound
    (show Tendsto T atTop (𝓝 S) from hLaw) hF hF₀ hSI hPI hSq
  change (∫ w, F w ∂(S : Measure (Segment × Segment))) = _ at hSIval
  rw [hSIval] at hResult
  refine hResult.congr fun n ↦ ?_
  change (∫ w, F w ∂(μ n).map (E n)) = ∫ x, G n p q x ∂μ n
  rw [integral_map (hE n).aemeasurable hF.measurable.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (hRead₁ n))

end NHBandPoisson
