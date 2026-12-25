module

public import NHBandPoisson.CriticalRingClippedMassLogEdgeIndependence
public import NHBandPoisson.CriticalRingWindowLogEdgeLaw

/-! Centered tests of a microscopic log edge decorrelate from clipped
mass at its initial site under the physical spectral-window law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringClippedMassLogEdgeTest {L : ℕ} (W : ℝ) (j : Fin L) (B : ℝ)
    (g : ℝ → ℝ) (a : ℝ) (x : Fin L → ℝ) : ℝ :=
  min (max 0 (x j)) B*(g (ringScaledLogMassEdge W j x)-a)

theorem measurable_ringClippedMassLogEdgeTest {L : ℕ} (W : ℝ) (j : Fin L)
    (B : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (a : ℝ) :
    Measurable (ringClippedMassLogEdgeTest W j B g a) :=
  ((measurable_const.max (measurable_pi_apply j)).min measurable_const).mul
    ((hg.comp (measurable_ringScaledLogMassEdge _ _)).sub_const _)

theorem abs_ringClippedMassLogEdgeTest_le {L : ℕ} (W : ℝ) (j : Fin L)
    {B C : ℝ} (hB : 0 ≤ B) {g : ℝ → ℝ} (hgB : ∀ y, |g y| ≤ C)
    {a : ℝ} (ha : |a| ≤ C) (x : Fin L → ℝ) :
    |ringClippedMassLogEdgeTest W j B g a x| ≤ (2*C)*B := by
  unfold ringClippedMassLogEdgeTest
  rw [abs_mul,abs_of_nonneg (le_min (le_max_left _ _) hB)]
  have h := (abs_sub (g (ringScaledLogMassEdge W j x)) a).trans
    ((add_le_add (hgB (ringScaledLogMassEdge W j x)) ha).trans_eq (by ring : C+C = 2*C))
  exact (mul_le_mul (min_le_right _ _) h (abs_nonneg _) hB).trans_eq (by ring)

theorem abs_integral_nearOriginGaussian_of_bound {g : ℝ → ℝ} {C : ℝ} (hgB : ∀ x, |g x| ≤ C) :
    |(∫ x, g x ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal)| ≤ C := by
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const
    (μ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal) (f := g) (C := C)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hgB x)
  simpa only [probReal_univ,mul_one] using h

theorem integral_rightPointwise_clippedMassLogEdge_eq_increment
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (B : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (a : ℝ) :
    let κ := rightPointwiseEigenlineKernel (m+1) k z
    let P := (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1)))
    let W : ℝ := (m+2:ℕ)
    let F (y : RingIncrements (k+1)) := min
      (ringScaledBlockMassReadout (k+1) W y (quadraticRingSiteTime (0:Fin (k+1)))) B
    let X := ringScaledLogIncrementCoordinate W (0:Fin (k+1))
    (∫ M, ringClippedMassLogEdgeTest W 0 B g a (scaledPhysicalBlockMass M) ∂κ) =
      ∫ y, F y*(g (X y)-a) ∂P := by
  intro κ P W F X
  let T (M : BandMatrix (m+2) (k+1)) := pinnedIncrementEquiv k (markedLogMassProfile M)
  let G (y : RingIncrements (k+1)) := F y*(g (X y)-a)
  have hT : Measurable T := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hS := continuous_ringScaledBlockMassReadout (Nat.succ_pos k) W
  have hF : Measurable F := ((continuous_eval_const _).comp hS).measurable.min measurable_const
  have hX : Measurable X := measurable_ringScaledLogIncrementCoordinate _ _
  have hG : Measurable G := hF.mul ((hg.comp hX).sub_const _)
  have hMap : P = κ.map T := rfl
  rw [hMap,integral_map hT.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment m k hk z,
    ae_normalizedProfileBlockMass_markedLogMassProfile_eq (m+1) k hk z hz,
    ae_rightPointwiseEigenlineKernel_blockMass_pos (m+1) k hk z] with M hEdge hMass hPos
  have hEdge' : ringScaledLogMassEdge W (0:Fin (k+1)) (scaledPhysicalBlockMass M) = X (T M) := hEdge
  have hF' : (scaledPhysicalBlockMass M) 0 =
      ringScaledBlockMassReadout (k+1) W (T M) (quadraticRingSiteTime (0:Fin (k+1))) := by
    rw [ringScaledBlockMassReadout_at_site k (by dsimp [W]; positivity),show T M =
      pinnedIncrementEquiv k (markedLogMassProfile M) from rfl,
      ContinuousLinearEquiv.symm_apply_apply,hMass 0]
    rfl
  have h₀ : 0 ≤ (scaledPhysicalBlockMass M) 0 := mul_nonneg (Nat.cast_nonneg _) (hPos 0).le
  change ringClippedMassLogEdgeTest W 0 B g a (scaledPhysicalBlockMass M) = G (T M)
  unfold ringClippedMassLogEdgeTest
  rw [max_eq_right h₀,hEdge',hF']

set_option maxHeartbeats 8000000 in
theorem eventually_uniform_abs_integral_rightPointwise_clippedLogEdge_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {g : ℝ → ℝ} (hg : Measurable g)
    (hgB : ∀ x, |g x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    let a := ∫ x, g x ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      |∫ M, ringClippedMassLogEdgeTest ((m n+2:ℕ):ℝ) (0:Fin (k n+1)) B g a
          (scaledPhysicalBlockMass M) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z| ≤ ε := by
  intro a
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let V (n : ℕ) (z : ℂ) := ∫ M, ringClippedMassLogEdgeTest ((m n+2:ℕ):ℝ)
    (0:Fin (k n+1)) B g a (scaledPhysicalBlockMass M) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z
  have hS (n : ℕ) : (S n).Nonempty := ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
  have hAll (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) : Tendsto (fun n ↦ V n (z n)) atTop (𝓝 0) := by
    have hE := tendsto_length_mul_norm_sq_of_disk (fun n ↦ show ‖z n‖ ≤ r n from hz n) hRadius
    have hq : Tendsto (fun n ↦ ‖z n‖^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hE
      exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_pos (k n))
    let x (n : ℕ) := if ‖z n‖^2 ≤ 1-(1/2:ℝ) then z n else 0
    have hx (n : ℕ) : ‖x n‖^2 ≤ 1-(1/2:ℝ) := by
      unfold x
      split_ifs with h
      · exact h
      · simp only [norm_zero]
        norm_num
    have heq : x =ᶠ[atTop] z := by
      filter_upwards [hq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1-1/2))] with n hn
      exact ite_eq_left (show ‖z n‖^2 ≤ 1-(1/2:ℝ) from hn.le)
    have hE' : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖x n‖^2) atTop (𝓝 0) := by
      apply hE.congr'
      filter_upwards [heq] with n hn
      rw [hn]
    have h := tendsto_clippedRingMass_logEdge_productError_zero_of_near_origin
      m k x hk hK hWidth hx hA₀ hLower hUpper hE'
      (fun n ↦ quadraticRingSiteTime (0:Fin (k n+1))) hB hC hg hgB
    apply h.congr'
    filter_upwards [heq] with n hn
    let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (x n) : Measure (RingIncrements (k n+1)))
    let W : ℝ := (m n+2:ℕ)
    let F (y : RingIncrements (k n+1)) := min
      (ringScaledBlockMassReadout (k n+1) W y (quadraticRingSiteTime (0:Fin (k n+1)))) B
    let X := ringScaledLogIncrementCoordinate W (0:Fin (k n+1))
    have hx₁ : ‖x n‖ ≤ 1 := by nlinarith only [hx n,sq_nonneg (‖x n‖-1)]
    have hInt := integral_rightPointwise_clippedMassLogEdge_eq_increment (m n) (k n) (hk n) (x n) hx₁ B hg a
    change V n (x n) = ∫ y, F y*(g (X y)-a) ∂P at hInt
    change (∫ y, F y*g (X y) ∂P)-(∫ y, F y ∂P)*a = V n (z n)
    rw [← hn,hInt]
    have hF : Measurable F := ((continuous_eval_const _).comp
      (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) W)).measurable.min measurable_const
    have hFB (y : RingIncrements (k n+1)) : |F y| ≤ B := by
      have h0 : 0 ≤ F y := le_min (ringScaledBlockMassPath_pos (Nat.succ_pos _) _ _ _).le hB
      rw [abs_of_nonneg h0]
      exact min_le_right _ _
    have hG : Measurable (fun y ↦ F y*g (X y)) :=
      hF.mul (hg.comp (measurable_ringScaledLogIncrementCoordinate _ _))
    have hGI : Integrable (fun y ↦ F y*g (X y)) P := by
      apply integrable_of_measurable_abs_le (M := B*C) hG
      intro y
      rw [abs_mul]
      exact mul_le_mul (hFB y) (hgB _) (abs_nonneg _) hB
    have hFI : Integrable F P := integrable_of_measurable_abs_le hF hFB
    have hEq (y : RingIncrements (k n+1)) : F y*(g (X y)-a) = F y*g (X y)-a*F y := by ring
    simp_rw [hEq]
    rw [integral_sub hGI (hFI.const_mul _),integral_const_mul,mul_comm a]
  have hForall := eventually_forall_mem_of_tendsto_along_selections S hS V 0 hAll
    (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hForall] with n hn z hz
  have h := Metric.mem_ball.mp (hn z hz)
  rw [Real.dist_eq,sub_zero] at h
  exact h.le

end NHBandPoisson
