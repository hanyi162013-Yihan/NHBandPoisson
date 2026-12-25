module

public import NHBandPoisson.PoissonRatioMarginalTolerance
public import NHBandPoisson.PoissonPrefactorTolerance

/-! Section 4.1, Step 4. Translate the integrated marginal in either
direction. The same good set works for all tilts, and the linear error
in the scaled distance can be chosen arbitrarily small. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


private theorem marginal_log_shift (k : ℕ) (r j : Fin (n+1)) {δ q p C ε : ℝ}
    (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2))
    (y : Fin n → ℝ) (hV : ProbePotentialSlope r j ((k:ℝ)+2) q p C y)
    (hP : let w := (k:ℝ)+2
          let x := probeRatioShift r j w q p
          let τ := (openBlockDistance r j:ℝ) / probeRatioScale w q
          ∃ g : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1,
            HasDerivAt (fun s ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q (y+s • x))) (g t) t ∧
              |g t - p*τ/2| ≤ τ*ε + 120/δ)
    (hR : C * probeRatioRemainder ((k:ℝ)+2) ≤ ε) (hε : 0 < ε) :
    let W := (k:ℝ)+2
    let τ := (openBlockDistance r j:ℝ) / probeRatioScale W q
    (-p) * probeLogRatio r j y + (τ * ((p - p^2)/2 - 2*ε) - (C + 120/δ)) ≤
      Real.log (growingDensityPinnedMarginalWeight k r q (y+probeRatioShift r j W q p)) -
      Real.log (growingDensityPinnedMarginalWeight k r q y) := by
  intro W τ
  let d := (openBlockDistance r j:ℝ)
  let x := probeRatioShift r j W q p
  let Y (t : ℝ) := y + t • x
  let F (t : ℝ) := Real.log (growingDensityPinnedMarginalWeight k r q (Y t))
  let V (t : ℝ) := openPathPotential (fun _ ↦ q) (Y t)
  let v (t : ℝ) := ∑ i,x i * openPathEdgeScore (fun _ ↦ q) (Y t) i
  let H (t : ℝ) := Real.log (growingDensityPinnedMarginalPrefactor k r q (Y t))
  obtain ⟨g,hH⟩ := hP
  have he : F = fun t ↦ -W * V t + H t := by
    funext t
    unfold F growingDensityPinnedMarginalWeight
    rw [Real.log_mul (Real.exp_pos _).ne'
      (growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide _).ne',Real.log_exp]
  have hF (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (-W*v t + g t) t := by
    have hv : HasDerivAt V (v t) t := hasDerivAt_openPathPotential (fun _ ↦ q) y x t
    rw [he]
    exact (hv.const_mul (-W)).add (hH t ht).1
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨hs,_,hs'⟩ := probeRatioScale_bounds hw hδ hq
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hr : C * probeRatioRemainder W * (d/W) ≤ ε*τ :=
    (mul_le_mul_of_nonneg_right hR (div_nonneg hd hw.le)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hd hs hs') hε.le)
  let E := (C + 120/δ) + τ*(2*ε - |p|/32)
  have hh (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      (-p) * probeLogRatio r j y + τ*((p/2 - |p|/32) - p^2*t) - E ≤ -W*v t + g t := by
    have hv : W * v t - p * (probeLogRatio r j y + p*τ*t) ≤ C + C * probeRatioRemainder W * (d/W) :=
      (abs_le.mp (hV t (Ioo_subset_Icc_self ht))).2
    have hg : -(τ*ε + 120/δ) ≤ g t - p*τ/2 :=
      (abs_le.mp (hH t (Ioo_subset_Icc_self ht)).2).1
    unfold E
    linarith only [hv,hg,hr]
  have h := probeLogShift_le hF hh
  simp only [F,Y,one_smul,zero_smul,add_zero] at h
  refine le_trans (le_of_eq ?_) h
  unfold probeTiltBracket E
  ring

/-- Before specializing the tilt, with arbitrary precision in the
coefficient of d/(Wα). This statement is pointwise on the common good set. -/
theorem poisson_marginal_log_shift {δ ε : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hε : 0<ε) :
    ∃ D > 0, ∃ N : ℕ, ∀ k n : ℕ, N ≤ k+2 → 0<n → n+1 ≤ (k+2)^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1), ∀ y ∈ probeScoreSet (k+2) r q,
    ∀ p : ℝ, |p| ≤ 1 →
    let W := (k:ℝ)+2
    let τ := (openBlockDistance r j:ℝ) / probeRatioScale W q
    (-p) * probeLogRatio r j y + (τ * ((p - p^2)/2 - ε) - D) ≤
      Real.log (growingDensityPinnedMarginalWeight k r q (y+probeRatioShift r j W q p)) -
      Real.log (growingDensityPinnedMarginalWeight k r q y) := by
  let C := max 1 ((2/δ) * (probeEnergyBase δ + probeEnergyCube δ))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨R,hR⟩ := poisson_fixed_flat_score_tolerance (half_pos hε) δ hδ hδ'
  have ht := (tendsto_openPathLogCubeCutoff_pow_div_sqrt
    (W:=fun W ↦ (W:ℝ)) tendsto_natCast_atTop_atTop 3).const_mul C
  rw [mul_zero] at ht
  obtain ⟨M,hM⟩ := eventually_probeIncrementScale δ
  obtain ⟨A,hA⟩ := probeRatio_width hδ C
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.and (ht.eventually_le_const (half_pos hε)))
  refine ⟨C + 120/δ,by positivity,max (max M N) (max A R),?_⟩
  intro k n hkn hn hn' q hq r j y hy p hp
  obtain ⟨u,hu,hy⟩ := hy
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨hW,he,hg,hg'⟩ := hM (k+2) (by omega)
    have hw := (hA (k+2) (by omega)).2.1
    push_cast at hw
    have hv := probePotentialSlope_of_score hW hn hn' he hg hδ hq hp hu hg'
      (show (2/δ) * (probeEnergyBase δ + probeEnergyCube δ) ≤ C from le_max_right _ _) r j hy
    obtain ⟨hF,hr⟩ := hN (k+2) (by omega)
    have hr' : C * probeRatioRemainder ((k:ℝ)+2) ≤ ε/2 := by
      simpa only [probeRatioRemainder,Nat.cast_add,Nat.cast_ofNat] using hr
    have hv' : ProbePotentialSlope r j ((k:ℝ)+2) q p C y := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hv
    have h := marginal_log_shift k r j hδ hq hw y hv' (probe_marginal_line_tolerance k r j
      (half_pos hε) hδ hq hp hw y (by
        intro t ht i hi
        have hY := probeRatioProfile_envelope hW hn hn' he hg hδ hq hp hu ht r j hy
        have hs := hF (n+1) hn hn' q hq r _ hY i ((show R≤k+2 by omega).trans hi)
        simpa only [Nat.cast_add,Nat.cast_ofNat] using hs)) hr' (half_pos hε)
    rw [two_mul,add_halves] at h
    exact h

end NHBandPoisson

