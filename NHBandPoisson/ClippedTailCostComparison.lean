module

public import NHBandPoisson.ClippedRealProbabilityLaw
public import NHBandPoisson.IntegratedProfileGrowingWindow
public import NHBandPoisson.ScaledUniformErrorDiagonal

/-! A uniform tail error controls the clipped transport cost by
the length of the clipping interval. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem toReal_realWassersteinOne_clipped_eq_integral_abs_tail_sub
    (P Q : ProbabilityMeasure ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (realWassersteinOne (clippedRealProbabilityLaw R P) (clippedRealProbabilityLaw R Q)).toReal =
      ∫ t in Ico (-R) R, |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)| := by
  rw [realWassersteinOne_clipped_eq_ofReal_integral_abs_tail_sub P Q hR,ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ ↦ abs_nonneg _

theorem abs_scaled_clipped_cost_sub_le_of_uniform_tail_bound
    (P P' Q : ProbabilityMeasure ℝ) {R A e : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, A*|(P : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)| ≤ e) :
    let W (U : ProbabilityMeasure ℝ) :=
      (realWassersteinOne (clippedRealProbabilityLaw R U) (clippedRealProbabilityLaw R Q)).toReal
    |A*(W P-W P')| ≤ (2*R)*e := by
  intro W
  let F (U : ProbabilityMeasure ℝ) (t : ℝ) := (U : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)
  let G (t : ℝ) := (P : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)
  let ν := volume.restrict (Ico (-R) R)
  have hVol : ν.real univ = 2*R := by
    change (volume.restrict (Ico (-R) R)).real univ = _
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ R-(-R))]
    ring
  have hW (U : ProbabilityMeasure ℝ) : W U = ∫ t, |F U t| ∂ν :=
    toReal_realWassersteinOne_clipped_eq_integral_abs_tail_sub U Q hR
  have hF (U : ProbabilityMeasure ℝ) : Integrable (F U) ν := integrableOn_tail_sub_Ico U Q _ _
  have hG : Integrable G ν := integrableOn_tail_sub_Ico P P' _ _
  have hE (t : ℝ) : F P t-F P' t = G t := by unfold F G; ring
  have hDist := abs_integral_abs_sub_le_integral_abs_sub (hF P) (hF P')
  simp_rw [hE] at hDist
  rw [abs_mul,abs_of_nonneg hA,hW P,hW P']
  haveI : IsFiniteMeasure ν :=
    ⟨by
      change (volume.restrict (Ico (-R) R)) univ < ∞
      rw [Measure.restrict_apply_univ,Real.volume_Ico]
      exact ENNReal.ofReal_lt_top⟩
  calc
    _ ≤ A*(∫ t, |G t| ∂ν) := mul_le_mul_of_nonneg_left hDist hA
    _ = ∫ t, A*|G t| ∂ν := (integral_const_mul ..).symm
    _ ≤ ∫ _, e ∂ν := integral_mono (hG.abs.const_mul A) (integrable_const e) h
    _ = _ := by rw [integral_const,hVol,smul_eq_mul]

theorem eventually_scaled_clipped_cost_of_uniform_scaled_tail
    {ι : Type*} (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (q : ℕ) (S : Set ι)
    (P : ℕ → ι → ProbabilityMeasure ℝ) (P' : ProbabilityMeasure ℝ)
    (hTail : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S, ∀ t : ℝ,
      |(N n:ℝ)^(q+1)*((P n i : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t))| < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ S, ∀ Q : ProbabilityMeasure ℝ,
      let W (U : ProbabilityMeasure ℝ) :=
        (realWassersteinOne (clippedRealProbabilityLaw (N n:ℝ) U)
          (clippedRealProbabilityLaw (N n:ℝ) Q)).toReal
      |(N n:ℝ)^q*(W (P n i)-W P')| < ε := by
  filter_upwards [hTail (ε/4) (by positivity),
    hN.eventually (eventually_gt_atTop (0:ℕ))] with n hTail hn i hi Q
  let R : ℝ := N n
  have hR : 0 < R := by unfold R; exact_mod_cast hn
  have hB (t : ℝ) : R^q*|(P n i : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)| ≤ (ε/4)/R := by
    apply (le_div_iff₀ hR).mpr
    have ht := (hTail i hi t).le
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N n:ℝ)^(q+1)),pow_succ] at ht
    simpa only [R,mul_right_comm] using ht
  have h := abs_scaled_clipped_cost_sub_le_of_uniform_tail_bound (P n i) P' Q hR.le (pow_nonneg hR.le q) hB
  have he : (2*R)*((ε/4)/R) = ε/2 := by field_simp <;> ring
  rw [he] at h
  exact h.trans_lt (half_lt_self hε)

theorem exists_diagonal_clipped_cost_comparison
    {ι : Type*} (p : ℕ) {S : ℕ → Set ι} (hS : Monotone S)
    (P : ℕ → ι → ProbabilityMeasure ℝ) (P' : ProbabilityMeasure ℝ)
    (hP : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ t : ℝ,
      |(P n i : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ q ≤ p, ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ Q : ProbabilityMeasure ℝ,
        let W (U : ProbabilityMeasure ℝ) :=
          (realWassersteinOne (clippedRealProbabilityLaw (N n:ℝ) U)
            (clippedRealProbabilityLaw (N n:ℝ) Q)).toReal
        |(N n:ℝ)^q*(W (P n i)-W P')| < ε := by
  obtain ⟨N,hMono,hN,hScaled⟩ := exists_monotone_atTop_diagonal_scaled_uniform_error (p+1) hS hP
  refine ⟨N,hMono,hN,?_⟩
  intro q hq k ε hε
  exact eventually_scaled_clipped_cost_of_uniform_scaled_tail N hN q (S k) P P'
    (hScaled (q+1) (by omega) k) ε hε

end NHBandPoisson
