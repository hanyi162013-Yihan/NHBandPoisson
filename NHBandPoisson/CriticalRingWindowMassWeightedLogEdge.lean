module

public import NHBandPoisson.CriticalRingWindowClippedLogEdgeLimit
public import NHBandPoisson.CriticalRingPhysicalMicroscopicMoments

/-! Removing the clipping gives Gaussian edge tests when weighted by
the physical mass of the initial block. Its expected mass is one. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem sub_clippedMass_le_sq_div {x B : ℝ} (hx : 0 ≤ x) (hB : 0 < B) :
    0 ≤ x-min (max 0 x) B ∧ x-min (max 0 x) B ≤ x^2/B := by
  rw [max_eq_right hx]
  refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
  rcases le_or_gt x B with h | h
  · rw [min_eq_left h,sub_self]
    positivity
  · rw [min_eq_right h.le]
    refine (sub_le_self _ hB.le).trans ((le_div_iff₀ hB).mpr ?_)
    simpa only [pow_two] using mul_le_mul_of_nonneg_left h.le hx

set_option maxHeartbeats 7000000 in
theorem eventually_abs_integral_ringWindow_massWeightedLogEdge_sub_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {C : ℝ} (hC : 0 ≤ C) {g : ℝ → ℝ} (hg : Measurable g)
    (hgB : ∀ x, |g x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    let a := ∫ x, g x ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      let Z := ringScaledLogMassEdge ((m n+2:ℕ):ℝ) (0:Fin (k n+1))
      |(∫ x, x 0*g (Z x) ∂P)-a| ≤ ε := by
  intro a
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨M,hM,hMom⟩ := exists_eventually_integral_ringWindowPhysicalBlockMass_site_sq_le
    m k hk hK hWidth hA zero_le_one hUpper r hr hr' hR U hU hSub hCount
  let B := (4*C*M+1)/ε
  have hB : 0 < B := by dsimp [B]; positivity
  have hBsmall : (2*C/B)*M ≤ ε/2 := by
    have he : (2*C/B)*M = (2*C*M)/B := by ring
    rw [he,div_le_iff₀ hB]
    have hEq : (ε/2)*B = 2*C*M+1/2 := by unfold B; field_simp [hε.ne']; ring
    rw [hEq]
    linarith
  have hClip := eventually_integral_ringWindow_clippedLogEdge_le
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount hB.le hC hg hgB (half_pos hε)
  filter_upwards [hCount,hMom,hClip] with n hPos hn hClip' left P Z
  let L := k n+1
  let G (x : Fin L → ℝ) := x 0*(g (Z x)-a)
  let F := ringClippedMassLogEdgeTest ((m n+2:ℕ):ℝ) (0:Fin L) B g a
  have ha : |a| ≤ C := abs_integral_nearOriginGaussian_of_bound hgB
  have hG₀ (x : ℝ) : |g x-a| ≤ 2*C :=
    (abs_sub _ _).trans ((add_le_add (hgB x) ha).trans_eq (by ring))
  have hMass : ∀ᵐ x ∂P, ∀ j : Fin L, 0 < x j ∧ x j ≤ (L:ℝ) :=
    ae_ringWindowPhysicalBlockMass_site_pos_le_length (m n) (k n) (hk n) left (hU n)
      (fun z hz ↦ (hSub n z hz).trans (hr' n)) hPos
  have hMean : (∫ x, x 0 ∂P) = 1 := integral_ringWindowPhysicalBlockMass_site_eq_one
    (m n) (k n) (hk n) left (hU n) (fun z hz ↦ (hSub n z hz).trans (hr' n)) hPos 0
  have hZ : Measurable Z := measurable_ringScaledLogMassEdge _ _
  have hF : Measurable F := measurable_ringClippedMassLogEdgeTest _ _ _ hg _
  have hG : Measurable G := (measurable_pi_apply _).mul ((hg.comp hZ).sub_const _)
  have hFI : Integrable F P :=
    integrable_of_measurable_abs_le hF (abs_ringClippedMassLogEdgeTest_le _ _ hB.le hgB ha)
  have hGI : Integrable G P := by
    apply Integrable.of_bound hG.aestronglyMeasurable ((L:ℝ)*(2*C))
    filter_upwards [hMass] with x hx
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hx 0).1]
    exact mul_le_mul (hx 0).2 (hG₀ _) (abs_nonneg _) (Nat.cast_nonneg _)
  have hAE : ∀ᵐ x ∂P, ‖G x-F x‖ ≤ (2*C/B)*(x 0)^2 := by
    filter_upwards [hMass] with x hx
    have h := sub_clippedMass_le_sq_div (hx 0).1.le hB
    have he : G x-F x = (x 0-min (max 0 (x 0)) B)*(g (Z x)-a) := by
      unfold G F ringClippedMassLogEdgeTest
      change x 0*(g (Z x)-a)-min (max 0 (x 0)) B*(g (Z x)-a) = _
      ring
    rw [Real.norm_eq_abs,he,abs_mul,abs_of_nonneg h.1]
    exact (mul_le_mul h.2 (hG₀ _) (abs_nonneg _) (div_nonneg (sq_nonneg _) hB.le)).trans_eq (by ring)
  have hD : |(∫ x, G x ∂P)-(∫ x, F x ∂P)| ≤ ε/2 := by
    rw [← integral_sub hGI hFI,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hn left 0).1.const_mul (2*C/B)) hAE).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hn left 0).2 (by positivity)).trans hBsmall
  have hFbound : |∫ x, F x ∂P| ≤ ε/2 := hClip' left
  have hGBound : |∫ x, G x ∂P| ≤ ε := by
    have he : (∫ x, G x ∂P) =
        ((∫ x, G x ∂P)-(∫ x, F x ∂P))+(∫ x, F x ∂P) := by ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add hD hFbound).trans_eq (by ring))
  have h0I : Integrable (fun x : Fin L → ℝ ↦ x 0) P := by
    refine Integrable.of_bound (measurable_pi_apply _).aestronglyMeasurable (L:ℝ) ?_
    filter_upwards [hMass] with x hx
    rw [Real.norm_of_nonneg (hx 0).1.le]
    exact (hx 0).2
  have hObs : Integrable (fun x ↦ x 0*g (Z x)) P := by
    apply Integrable.of_bound ((measurable_pi_apply _).mul (hg.comp hZ)).aestronglyMeasurable ((L:ℝ)*C)
    filter_upwards [hMass] with x hx
    change ‖x 0*g (Z x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hx 0).1]
    exact mul_le_mul (hx 0).2 (hgB _) (abs_nonneg _) (Nat.cast_nonneg _)
  have he : (∫ x, G x ∂P) = (∫ x, x 0*g (Z x) ∂P)-a := by
    have hEq (x : Fin L → ℝ) : G x = x 0*g (Z x)-a*x 0 := by unfold G; ring
    simp_rw [hEq]
    rw [integral_sub hObs (h0I.const_mul _),integral_const_mul,hMean,mul_one]
  rwa [he] at hGBound

end NHBandPoisson
