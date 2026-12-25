module

public import NHBandPoisson.PoissonRatioTranslation
public import NHBandPoisson.OpenPathLogSquaredWidthCutoffs

/-! Section 4.1, Steps 3 and 4. Parametrize a translation by the unit
interval so the same argument treats both signs of p. Subtracting the
quadratic part before applying the mean value theorem integrates the
linear drift exactly. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeTiltBracket (p : ℝ) := (p - p^2)/2 - |p|/32

theorem probeTiltBracket_values :
    probeTiltBracket (1/2) = 7/64 ∧ probeTiltBracket (3/4) = 9/128 ∧
    probeTiltBracket (-1/2) = -25/64 := by
  norm_num [probeTiltBracket]

theorem probeLogShift_le {f g : ℝ → ℝ} {p S τ E : ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1,HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo (0:ℝ) 1,
      -p*S + τ*((p/2 - |p|/32) - p^2*t) - E ≤ g t) :
    -p*S + (τ * probeTiltBracket p - E) ≤ f 1 - f 0 := by
  let F (t : ℝ) := f t + (τ * p^2 / 2) * t^2
  let G (t : ℝ) := g t + (τ * p^2 / 2) * (2*t)
  have hF (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (G t) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ s^2) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact (hf t ht).add (hd.const_mul _)
  have hc : ContinuousOn F (Icc (0:ℝ) 1) := fun t ht ↦
    (hF t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one hc
    (fun t ht ↦ hF t (Ioo_subset_Icc_self ht))
  norm_num [G,F] at he
  unfold probeTiltBracket
  linarith only [he,hg t ht]

def probeRatioScale (W q : ℝ) := W * (2*(1-q)/3)

def probeRatioRemainder (W : ℝ) := openPathLogCubeCutoff W ^ 3 / Real.sqrt W

def probeRatioDirection (r j : Fin (n+1)) (i : Fin n) : ℝ :=
  (if i.val < r.val then 1 else 0) - (if i.val < j.val then 1 else 0)

def probeRatioShift (r j : Fin (n+1)) (W q p : ℝ) : Fin n → ℝ :=
  (p / probeRatioScale W q) • probeRatioDirection r j

def probeRatioGain (W q p C d : ℝ) :=
  d / probeRatioScale W q * probeTiltBracket p - (2*C + C * probeRatioRemainder W * (d/W))

/-- The two directional estimates on a translated good profile.
The derivatives here include the displacement p/(Wα), so that the
error O(W) from the exceptional vertex is an O(1) term. -/
def ProbeRatioSlopes (k : ℕ) (r j : Fin (n+1)) (q p C : ℝ) (y : Fin n → ℝ) : Prop :=
  let W := (k:ℝ)+2
  let x := probeRatioShift r j W q p
  let d := (openBlockDistance r j:ℝ)
  let τ := d / probeRatioScale W q
  let Y (t : ℝ) := y + t • x
  (∀ t ∈ Icc (0:ℝ) 1,
    |W * (∑ i, x i * openPathEdgeScore (fun _ ↦ q) (Y t) i) -
      p*(probeLogRatio r j y + p*τ*t)| ≤ C + C * probeRatioRemainder W * (d/W)) ∧
  ∃ g : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q (Y s))) (g t) t ∧
      |g t - p*τ/2| ≤ |p| * τ/32+C

theorem probeRatioShift_lower (k : ℕ) (r j : Fin (n+1)) {δ q p C : ℝ}
    (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2))
    (y : Fin n → ℝ) (hs : ProbeRatioSlopes k r j q p C y) :
    -p * probeLogRatio r j y +
      probeRatioGain ((k:ℝ)+2) q p C (openBlockDistance r j) ≤
      Real.log (growingDensityPinnedMarginalWeight k r q
        (y+probeRatioShift r j ((k:ℝ)+2) q p)) - Real.log (growingDensityPinnedMarginalWeight k r q y) := by
  let W := (k:ℝ)+2
  let d := (openBlockDistance r j:ℝ)
  let τ := d / probeRatioScale W q
  let x := probeRatioShift r j W q p
  let Y (t : ℝ) := y + t • x
  let F (t : ℝ) := Real.log (growingDensityPinnedMarginalWeight k r q (Y t))
  let V (t : ℝ) := openPathPotential (fun _ ↦ q) (Y t)
  let v (t : ℝ) := ∑ i,x i * openPathEdgeScore (fun _ ↦ q) (Y t) i
  let H (t : ℝ) := Real.log (growingDensityPinnedMarginalPrefactor k r q (Y t))
  obtain ⟨hV,g,hH⟩ := hs
  have he : F = fun t ↦ -W * V t + H t := by
    funext t
    unfold F growingDensityPinnedMarginalWeight
    rw [Real.log_mul (Real.exp_pos _).ne'
      (growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide _).ne',Real.log_exp]
  have hF (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (-W*v t + g t) t := by
    have hv : HasDerivAt V (v t) t := hasDerivAt_openPathPotential (fun _ ↦ q) y x t
    rw [he]
    exact (hv.const_mul (-W)).add (hH t ht).1
  have hh (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      -p * probeLogRatio r j y + τ*((p/2 - |p|/32) - p^2*t) -
        (2*C + C * probeRatioRemainder W * (d/W)) ≤ -W*v t + g t := by
    have hv : W * v t - p * (probeLogRatio r j y + p*τ*t) ≤ C + C * probeRatioRemainder W * (d/W) :=
      (abs_le.mp (hV t (Ioo_subset_Icc_self ht))).2
    have hg : -(|p| * τ/32+C) ≤ g t - p*τ/2 :=
      (abs_le.mp (hH t (Ioo_subset_Icc_self ht)).2).1
    linarith only [hv,hg]
  have h := probeLogShift_le hF hh
  simp only [F,Y,one_smul,zero_smul,add_zero] at h
  exact h

end NHBandPoisson

