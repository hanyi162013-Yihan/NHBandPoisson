module

public import NHBandPoisson.CriticalRingExpectedLogMassLimit
public import NHBandPoisson.CriticalRingMassZoomLaw
public import NHBandPoisson.TightnessFromUniformEventBounds

/-! The full mesoscopic log-mass path laws are tight. The comparison
with the quadratic reference transfers tightness under the zoom map,
whose normalization exactly cancels the two powers of time separation
in the fourth-moment bound. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

theorem unitIntervalScaledTime_zero (h : unitInterval) : unitIntervalScaledTime h 0 = 0 := by
  apply Subtype.ext
  exact mul_zero _

theorem dist_unitIntervalScaledTime (h s t : unitInterval) :
    dist (unitIntervalScaledTime h s) (unitIntervalScaledTime h t) = (h:ℝ)*dist s t := by
  simp only [Subtype.dist_eq,Real.dist_eq,unitIntervalScaledTime,ContinuousMap.coe_mk]
  rw [← mul_sub,abs_mul,abs_of_nonneg h.2.1]

theorem criticalRingMassZoomPath_apply (h : unitInterval) (f : Path) (t : unitInterval) :
    criticalRingMassZoomPath h f t = (Real.sqrt (h:ℝ))⁻¹*(f (unitIntervalScaledTime h t)-f 0) := rfl

theorem criticalRingMassZoomPath_zero (h : unitInterval) (f : Path) :
    criticalRingMassZoomPath h f 0 = 0 := by
  rw [criticalRingMassZoomPath_apply,unitIntervalScaledTime_zero,sub_self,mul_zero]

def ringWindowMesoscopicLogPathProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ)
    (b : Fin (k+1)) : ProbabilityMeasure Path :=
  (ringWindowLogMassProbability (W := W) k left U).map (criticalRingMassZoomPath (quadraticRingSiteTime b))

set_option maxHeartbeats 9800000 in
theorem fourth_increment_quadraticRingInterpolatedPathLaw_zoom {W : ℝ} (hW : 0 < W)
    {L : ℕ} (hL : 0 < L) (h : unitInterval) (h₀ : 0 < (h:ℝ)) (s t : unitInterval) :
    let P := ((quadraticRingInterpolatedPathLaw 0 W L).map (criticalRingMassZoomPath h) : Measure Path)
    Integrable (fun f ↦ dist (f s) (f t)^4) P ∧
      (∫ f, dist (f s) (f t)^4 ∂P) ≤ (243:ℝ)*dist s t^2 := by
  intro P
  let μ := (quadraticRingInterpolatedPathLaw 0 W L : Measure Path)
  let F := criticalRingMassZoomPath h
  let G (f : Path) := dist (f s) (f t)^4
  let H (f : Path) := dist (f (unitIntervalScaledTime h s)) (f (unitIntervalScaledTime h t))^4
  let c := (Real.sqrt (h:ℝ))⁻¹
  have hF : Measurable F := (continuous_criticalRingMassZoomPath h).measurable
  have hG : Continuous G := ((continuous_eval_const s).dist (continuous_eval_const t)).pow 4
  have hRead : G ∘ F = fun f ↦ c^4*H f := by
    funext f
    simp only [G,Function.comp_apply,F,criticalRingMassZoomPath_apply,H,Real.dist_eq]
    rw [show c*(f (unitIntervalScaledTime h s)-f 0)-c*(f (unitIntervalScaledTime h t)-f 0) =
      c*(f (unitIntervalScaledTime h s)-f (unitIntervalScaledTime h t)) by ring,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow]
  have hRef := fourth_increment_quadraticRingInterpolatedPathLaw
    (q := 0) (δ := 1/2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    hW hL (unitIntervalScaledTime h s) (unitIntervalScaledTime h t)
  change Integrable H μ ∧ (∫ f, H f ∂μ) ≤ 3/(2*(1/2)/9)^2*dist (unitIntervalScaledTime h s) (unitIntervalScaledTime h t)^2 at hRef
  change Integrable G (μ.map F) ∧ (∫ f, G f ∂μ.map F) ≤ _
  constructor
  · rw [integrable_map_measure hG.aestronglyMeasurable hF.aemeasurable,hRead]
    exact hRef.1.const_mul _
  · rw [integral_map hF.aemeasurable hG.aestronglyMeasurable]
    change (∫ f, (G ∘ F) f ∂μ) ≤ _
    rw [hRead,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hRef.2 (by positivity [show 0 ≤ c by exact inv_nonneg.mpr (Real.sqrt_nonneg _)])).trans_eq ?_
    rw [dist_unitIntervalScaledTime]
    have hc : c^4 = ((h:ℝ)^2)⁻¹ := by
      unfold c
      rw [inv_pow,show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt h₀.le]
    rw [hc,mul_pow]
    field_simp [h₀.ne']
    ring

theorem isTightMeasureSet_ringWindowMesoscopicLogPathProbability_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val) :
    IsTightMeasureSet (range fun n ↦
      (ringWindowMesoscopicLogPathProbability (W := m n+2) (k n) (left n) (U n) (b n) : Measure Path)) := by
  let F (n : ℕ) := criticalRingMassZoomPath (quadraticRingSiteTime (b n))
  let P (n : ℕ) := ringWindowLogMassProbability (W := m n+2) (k n) (left n) (U n)
  let Q (n : ℕ) := quadraticRingInterpolatedPathLaw 0 ((m n+2:ℕ):ℝ) (k n+1)
  have hF (n : ℕ) : Measurable (F n) := (continuous_criticalRingMassZoomPath _).measurable
  have hQT : IsTightMeasureSet (range fun n ↦ ((Q n).map (F n) : Measure Path)) := by
    apply isTightMeasureSet_range_of_fourth_bound _ (B := 243) (by norm_num)
    · intro n
      let S : Set Path := {f | f 0 = 0}
      have hS : MeasurableSet S :=
        measurableSet_eq_fun (continuous_eval_const (0:unitInterval)).measurable measurable_const
      change ∀ᵐ f ∂(Q n : Measure Path).map (F n), f ∈ S
      exact (ae_map_iff (hF n).aemeasurable hS).mpr (ae_of_all _ (criticalRingMassZoomPath_zero _))
    · intro n s t
      have hTime : 0 < (quadraticRingSiteTime (b n):ℝ) :=
        div_pos (Nat.cast_pos.mpr (hb n)) (Nat.cast_pos.mpr (Nat.succ_pos _))
      exact fourth_increment_quadraticRingInterpolatedPathLaw_zoom (by positivity)
        (Nat.succ_pos _) _ hTime s t
  obtain ⟨C,hC,d,hd,hComp⟩ := exists_eventually_ringWindowLogMassProbability_comp
    m k hk hWidth hA hUpper r hr hr' hRadius U hU hSub hCount
  apply isTightMeasureSet_range_of_eventually_measureReal_le_sqrt
    (fun n ↦ (P n).map (F n)) (fun n ↦ (Q n).map (F n)) hQT hC d hd
  filter_upwards [hComp] with n hn S hS
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (hF n) hS,map_measureReal_apply (hF n) hS]
  exact (hn (left n) _ (hS.preimage (hF n))).1

end NHBandPoisson
