module

public import NHBandPoisson.LogSquaredGibbsClipping
public import NHBandPoisson.RingEigenlineBoundedWidthTightness

/-! The actual ring eigenline increment law admits event comparison
uniformly over positive cutoffs up to a fixed squared logarithm. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 7500000 in
theorem exists_eventually_rightEigenlineIncrementLaw_comp_quad_of_logSquaredClipping
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hS : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hE : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop, ∀ u : ℝ, 0 < u →
      u ≤ D*(Real.log ((m n+2:ℕ):ℝ))^2 →
      ∀ S : Set (RingIncrements (k n+1)), MeasurableSet S →
        let e := 2*((k n+1:ℕ):ℝ)*Real.exp (-u)
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
        let Q := (quadraticRingGaussianIncrementLaw (‖z n‖^2) ((m n+2:ℕ):ℝ) (k n) :
          Measure (RingIncrements (k n+1)))
        P.real S ≤ e+K*(Real.sqrt e+Real.sqrt (Q.real S)) ∧
          Q.real S ≤ K*(Real.sqrt (e+K*Real.sqrt e)+Real.sqrt (P.real S)) := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let M (n : ℕ) : ℝ := (k n+1:ℕ)
  let q (n : ℕ) := ‖z n‖^2
  let L (n : ℕ) := 44+24*Real.sqrt (3*W n)*‖z n‖
  let H (n : ℕ) (y : RingIncrements (k n+1)) :=
    Real.log (ringJacobianPrefactor (m n) (k n) (z n) y).toReal
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hM (n : ℕ) : 0 ≤ M n := Nat.cast_nonneg _
  have hL (n : ℕ) : 0 ≤ L n := by unfold L; positivity
  let B₀ := 2*(44:ℝ)^2*A+6*(24:ℝ)^2*B
  have hD₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hSlope : ∀ᶠ n in atTop, M n*L n^2/W n ≤ B₀ := by
    filter_upwards [hS,hE] with n hs he
    let a := (44:ℝ)
    let b := 24*Real.sqrt (3*W n)*‖z n‖
    have hP : L n^2 ≤ 2*(a^2+b^2) := by
      change (a+b)^2 ≤ _
      nlinarith only [sq_nonneg (a-b)]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (hM n)) (hW n).le
    have heq : M n*(2*(a^2+b^2))/W n = 2*(44:ℝ)^2*(M n/W n)+6*(24:ℝ)^2*(M n*q n) := by
      unfold a b
      rw [mul_pow ((24:ℝ)*_) _ 2,mul_pow (24:ℝ) _ 2,
        Real.sq_sqrt (by positivity : 0 ≤ 3*W n)]
      change _ = 2*(44:ℝ)^2*(M n/W n)+6*(24:ℝ)^2*(M n*‖z n‖^2)
      field_simp [(hW n).ne']
      ring
    rw [heq] at h
    refine h.trans ?_
    dsimp [B₀]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
      (mul_le_mul_of_nonneg_left he (by norm_num))
  have hH (n : ℕ) : Measurable (H n) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip (n : ℕ) := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_gibbsWeight_jacobian (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    unfold W H q
    simpa only [← hGibbs n] using ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  have hLaw (n : ℕ) : rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) =
      pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) := by
    rw [rightEigenlineIncrementLaw_eq_profile _ _ (hk n) _ (hz n),
      pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ (hk n) _ (hz n) (q n)
        (hH n) (hGibbs n) (hFin n)]
  obtain ⟨J,hJ,hCmp⟩ := exists_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_clipping
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  let K := Real.exp (16*J*(A+B₀))
  refine ⟨K,Real.exp_pos _,?_⟩
  filter_upwards [hBulk,hS,hSlope,eventually_gibbsIncrementRadius_clipping_of_logSquared
    (by norm_num : (0:ℝ) < 1/2) (fun n ↦ k n+1) (fun n ↦ Nat.succ_le_succ (Nat.zero_le _))
    W L hW hL hWidth hD₀ hD (by positivity : 0 ≤ 16*J) hSlope] with n hBn hSn hLn hGn u hu hU S hSet
  obtain ⟨hr,hT⟩ := hGn.2 u hu.le hU
  have h := hCmp (hq n) hBn (hW n) (hL n) hGn.1 hu (k n) (by have := hk n; omega)
    (H n) (hH n) (hLip n) (hFin n) hr hT hSet
  let e := 2*M n*Real.exp (-u)
  let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n+1)))
  let c := Real.exp (16*J*(M n/W n+M n*L n^2/W n))
  have hc : c ≤ K := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add hSn hLn) (by positivity))
  dsimp only
  rw [hLaw]
  refine ⟨h.1.trans (add_le_add (le_refl e) (mul_le_mul_of_nonneg_right hc (by positivity))),?_⟩
  have he : e+c*Real.sqrt e ≤ e+K*Real.sqrt e :=
    add_le_add (le_refl e) (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
  exact h.2.trans (mul_le_mul hc (add_le_add (Real.sqrt_le_sqrt he) le_rfl) (by positivity)
    (Real.exp_nonneg _))

theorem exists_eventually_rightEigenlineIncrementLaw_le_quad_of_logSquaredClipping
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hS : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hE : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop, ∀ u : ℝ, 0 < u →
      u ≤ D*(Real.log ((m n+2:ℕ):ℝ))^2 →
      ∀ S : Set (RingIncrements (k n+1)), MeasurableSet S →
        let e := 2*((k n+1:ℕ):ℝ)*Real.exp (-u)
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
        let Q := (quadraticRingGaussianIncrementLaw (‖z n‖^2) ((m n+2:ℕ):ℝ) (k n) :
          Measure (RingIncrements (k n+1)))
        P.real S ≤ e+K*(Real.sqrt e+Real.sqrt (Q.real S)) := by
  obtain ⟨K,hK,h⟩ := exists_eventually_rightEigenlineIncrementLaw_comp_quad_of_logSquaredClipping
    m k z hk hz hWidth hBulk hA hB hD hS hE
  exact ⟨K,hK,h.mono fun n hn u hu hU S hM ↦ (hn u hu hU S hM).1⟩

end NHBandPoisson
