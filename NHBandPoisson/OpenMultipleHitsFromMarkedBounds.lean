module

public import NHBandPoisson.OpenSpectralInverseMoment
public import NHBandPoisson.OpenMultipleHitCompanion
public import NHBandPoisson.PoissonPathErrors

/-! The two marked density bounds imply the unweighted disk estimate
used by the Poisson reduction. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem complexVolume_ball_eq_ofReal (z : ℂ) {r : ℝ} (hr : 0≤r) :
    volume (ball z r)=ENNReal.ofReal (Real.pi*r^2) := by
  rw [Complex.volume_ball,mul_comm,ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.ofReal_pow hr,
    ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]

set_option maxHeartbeats 1200000 in
theorem expectedOpenDiskMultipleHit_le_of_markedBounds (hW : 0<W) (hℓ : 0<ℓ)
    (z : ℂ) {r C D : ℝ} (hr : 0<r) (hC : 0≤C) (hD : 0≤D)
    (hOverlap : ∀ᵐ x ∂(volume : Measure ℂ).restrict (ball z r),
      boxMarkedDensity (W := W) (ℓ := ℓ) (fun p ↦ OpenAdjacent p.1.1 p.2.1)
        (boxSpectralInversePowerMark OpenAdjacent 2) x≤ENNReal.ofReal C)
    (hComp : ∀ i : Site W ℓ, (∫⁻ x in ball z r,
      boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r) x)≤
      ENNReal.ofReal (D*(Real.pi*r^2)*(r*Real.sqrt ((W*ℓ:ℕ):ℝ)*Real.log (2*((W*ℓ:ℕ):ℝ))))) :
    expectedOpenDiskMultipleHit W ℓ z r≤
      Real.sqrt (C*D)*((W*ℓ:ℕ):ℝ)*(Real.pi*r^2)*
        Real.sqrt (r*Real.sqrt ((W*ℓ:ℕ):ℝ)*Real.log (2*((W*ℓ:ℕ):ℝ))) := by
  let n := (W*ℓ:ℕ)
  let V := Real.pi*r^2
  let m := (n:ℝ)*V
  let t := r*Real.sqrt (n:ℝ)*Real.log (2*(n:ℝ))
  let μ := openSpectralCountingLaw W ℓ
  let U := openSpectralDiskEvent (W := W) (ℓ := ℓ) z r
  let S := openSpectralDiskMultipleHitEvent (W := W) (ℓ := ℓ) z r
  have hV : 0≤V := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  have hm : 0≤m := mul_nonneg (Nat.cast_nonneg _) hV
  have hn : 1≤(n:ℝ) := by exact_mod_cast (Nat.mul_pos hW hℓ)
  have ht : 0≤t := mul_nonneg (mul_nonneg hr.le (Real.sqrt_nonneg _))
    (Real.log_nonneg (by linarith only [hn]))
  have hA : (∫⁻ p in U, (openSpectralAggregateRowMark p)⁻¹ ∂μ)≤ENNReal.ofReal (C*m) := by
    rw [lintegral_openSpectralAggregateRowMark_inv hW hℓ z r]
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae hOverlap) zero_le |>.trans_eq ?_
    rw [lintegral_const,Measure.restrict_apply_univ,complexVolume_ball_eq_ofReal z hr.le]
    change (n:ℝ≥0∞)*(ENNReal.ofReal C*ENNReal.ofReal V)=_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    unfold m
    ring
  have hB : (∫⁻ p in S, openSpectralAggregateRowMark p ∂μ)≤ENNReal.ofReal (D*m*t) := by
    refine (lintegral_openSpectralAggregateRowMark_multipleHit_le hW z r).trans ?_
    refine (Finset.sum_le_sum (fun i _ ↦ hComp i)).trans_eq ?_
    change (∑ _i : Site W ℓ, ENNReal.ofReal (D*V*t))=_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_site,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    unfold m n
    ring
  have hs : (0:ℝ)≤1/2 := by norm_num
  have h := (ofReal_expectedOpenDiskMultipleHit_le_marked_moments (ℓ := ℓ) hW z r).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hA hs) (ENNReal.rpow_le_rpow hB hs))
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hs,← ENNReal.ofReal_mul (mul_nonneg hC hm),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hC hm) (mul_nonneg (mul_nonneg hD hm) ht)) hs,
    ← Real.sqrt_eq_rpow] at h
  have hReal := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp h
  rw [show C*m*(D*m*t)=(C*D)*(m^2*t) by ring,
    Real.sqrt_mul (mul_nonneg hC hD),Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq hm] at hReal
  calc
    _ ≤ Real.sqrt (C*D)*m*Real.sqrt t := by simpa only [mul_assoc] using hReal
    _ = _ := by unfold m V t n; ring

end NHBandPoisson
