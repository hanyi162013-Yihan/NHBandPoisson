module

public import NHBandPoisson.CrossoverPathEquation
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Stability of the linear equation in the mixed-source determinant. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "J" => Icc (0:ℝ) 1

private theorem crossover_rightInterval_mem {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    J ∈ 𝓝[Ici t] t := by
  have hA : Iio (1:ℝ) ∈ 𝓝[Ici t] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)
  filter_upwards [hA, self_mem_nhdsWithin] with s hs hts
  exact ⟨ht.1.trans hts, hs.le⟩

theorem norm_crossoverLinearODE_sub_le_gronwall {R : Type*}
    [NormedRing R] [NormedSpace ℝ R]
    {C D Φ Ψ : ℝ → R} {K B δ ε : ℝ}
    (hΦ : ∀ t ∈ J, HasDerivWithinAt Φ (C t * Φ t) J t)
    (hΨ : ∀ t ∈ J, HasDerivWithinAt Ψ (D t * Ψ t) J t)
    (hInit : ‖Φ 0 - Ψ 0‖ ≤ δ)
    (hC : ∀ t ∈ J, ‖C t‖ ≤ K) (hB : ∀ t ∈ J, ‖Ψ t‖ ≤ B)
    (hCD : ∀ t ∈ J, ‖C t - D t‖ ≤ ε) (hε : 0 ≤ ε) :
    ∀ t ∈ J, ‖Φ t - Ψ t‖ ≤ gronwallBound δ K (ε * B) t := by
  have hCont : ContinuousOn (fun t ↦ Φ t - Ψ t) J := by
    intro t ht
    exact (hΦ t ht).continuousWithinAt.sub (hΨ t ht).continuousWithinAt
  have hD (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (fun t ↦ Φ t - Ψ t) (C t * Φ t - D t * Ψ t) (Ici t) t :=
    ((hΦ t (mem_Icc_of_Ico ht)).sub (hΨ t (mem_Icc_of_Ico ht))).mono_of_mem_nhdsWithin
      (crossover_rightInterval_mem ht)
  have hBound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖C t * Φ t - D t * Ψ t‖ ≤ K * ‖Φ t - Ψ t‖ + ε * B := by
    have ht' := mem_Icc_of_Ico ht
    rw [show C t * Φ t - D t * Ψ t = C t * (Φ t - Ψ t) + (C t - D t) * Ψ t by noncomm_ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC t ht') (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (hCD t ht') (hB t ht') (norm_nonneg _) hε)))
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le hCont hD hInit hBound

theorem tendstoUniformlyOn_crossoverLinearODE {ι R : Type*}
    [NormedRing R] [NormedSpace ℝ R] {l : Filter ι}
    {C Φ : ℝ → R} {Cn Φn : ι → ℝ → R}
    (hC : ContinuousOn C J) (hCn : TendstoUniformlyOn Cn C l J)
    (hΦ : ∀ t ∈ J, HasDerivWithinAt Φ (C t * Φ t) J t)
    (hΦn : ∀ n, ∀ t ∈ J, HasDerivWithinAt (Φn n) (Cn n t * Φn n t) J t)
    (hInit : ∀ n, Φn n 0 = Φ 0) :
    TendstoUniformlyOn Φn Φ l J := by
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have hCont : ContinuousOn Φ J := fun t ht ↦ (hΦ t ht).continuousWithinAt
  obtain ⟨c, hc, hCmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hC.norm
  obtain ⟨p, hp, hPmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hCont.norm
  let K := ‖C c‖ + 1
  let B := ‖Φ p‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := norm_nonneg _
  have hGr : Continuous (fun e : ℝ ↦ gronwallBound 0 K (e * B) 1) :=
    (gronwallBound_continuous_ε 0 K 1).comp (continuous_id.mul_const B)
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη ↦ ?_
  have hNear : (fun e : ℝ ↦ gronwallBound 0 K (e * B) 1) ⁻¹' Iio η ∈ 𝓝 (0:ℝ) := by
    apply hGr.continuousAt
    apply Iio_mem_nhds
    simpa only [zero_mul, gronwallBound_ε0_δ0] using hη
  obtain ⟨e, he, he'⟩ := Metric.mem_nhds_iff.mp hNear
  have heHalf : e / 2 ∈ Metric.ball (0:ℝ) e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos he)]
    linarith
  have hSmall : gronwallBound 0 K (e / 2 * B) 1 < η := he' heHalf
  have hNear1 := Metric.tendstoUniformlyOn_iff.mp hCn 1 zero_lt_one
  have hNear2 := Metric.tendstoUniformlyOn_iff.mp hCn (e / 2) (half_pos he)
  filter_upwards [hNear1, hNear2] with n hn1 hn2
  have hCnK (t : ℝ) (ht : t ∈ J) : ‖Cn n t‖ ≤ K := by
    have hDist : ‖Cn n t - C t‖ ≤ 1 := by
      have h := (hn1 t ht).le
      rwa [dist_comm, dist_eq_norm] at h
    calc
      ‖Cn n t‖ ≤ ‖Cn n t - C t‖ + ‖C t‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Cn n t - C t) (C t)
      _ ≤ K := by
        have hMax : ‖C t‖ ≤ ‖C c‖ := hCmax ht
        dsimp only [K]
        linarith
  have hGap (t : ℝ) (ht : t ∈ J) : ‖Cn n t - C t‖ ≤ e / 2 := by
    have h := (hn2 t ht).le
    rwa [dist_comm, dist_eq_norm] at h
  have hG := norm_crossoverLinearODE_sub_le_gronwall (hΦn n) hΦ
    (show ‖Φn n 0 - Φ 0‖ ≤ 0 by rw [hInit, sub_self, norm_zero]) hCnK
    (fun t ht ↦ hPmax ht : ∀ t ∈ J, ‖Φ t‖ ≤ B) hGap (half_pos he).le
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (hG t ht).trans_lt
    ((gronwallBound_mono le_rfl (mul_nonneg (half_pos he).le hB) hK ht.2).trans_lt hSmall)

end NHBandPoisson
