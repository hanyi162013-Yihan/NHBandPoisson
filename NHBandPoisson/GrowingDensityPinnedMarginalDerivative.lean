module

public import NHBandPoisson.GrowingDensityIncrementTiltDerivative
public import NHBandPoisson.GrowingDensityBetaBranchDerivative
public import NHBandPoisson.GrowingDensityPinnedBetaMarginal

/-! The true increment marginal has differentiable coordinate slices and
a global score bound of order `W`, as required for clipped IBP. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

theorem differentiableAt_growingDensityPinnedMarginalPrefactor_coordinate (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) (q : ℝ) (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    DifferentiableAt ℝ (fun t ↦ growingDensityPinnedMarginalPrefactor k r q
      (openPathCoordinateShift y i t)) s := by
  let V (t : ℝ) := growingDensityIncrementTilt r q (openPathCoordinateShift y i t)
  have hV : DifferentiableAt ℝ V s := differentiableAt_growingDensityIncrementTilt_coordinate r q y i s
  have hB (b : Bool) := differentiableAt_growingDensityPinnedBranchPrefactor_coordinate
    (W := k+2) r b q y i s
  have hI (a : ℕ) : DifferentiableAt ℝ (fun t ↦ growingDensityPinBetaMoment k a (V t)) s :=
    (hasDerivAt_growingDensityPinBetaMoment k a (V s)).differentiableAt.comp s hV
  exact ((hB false).mul (hI 1)).add ((hB true).mul ((hI 0).sub (hI 1)))

theorem differentiableAt_log_growingDensityPinnedMarginalPrefactor_coordinate (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) {q δ : ℝ} (hδ : 0 < δ) (hq : q∈Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    DifferentiableAt ℝ (fun t ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q
      (openPathCoordinateShift y i t))) s :=
  (differentiableAt_growingDensityPinnedMarginalPrefactor_coordinate k r q y i s).log
    (growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide _).ne'

set_option maxHeartbeats 500000 in
theorem abs_growingDensityPartialDeriv_log_pinnedMarginalPrefactor_le (k : ℕ) {n : ℕ}
    (r : Fin (n+2)) {q δ : ℝ} (hδ : 0 < δ) (hq : q∈Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    |growingDensityPartialDeriv i (fun x ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q x)) y| ≤
      20+3*q*((k:ℝ)+2) := by
  let X (s : ℝ) := openPathCoordinateShift y i s
  let V (s : ℝ) := growingDensityIncrementTilt r q (X s)
  let B (b : Bool) (s : ℝ) := growingDensityPinnedBranchPrefactor (k+2) r b q (X s)
  let P (s : ℝ) := growingDensityPinnedMarginalPrefactor k r q (X s)
  let w : ℝ := (k:ℝ)+2
  let I (a : ℕ) := growingDensityPinBetaMoment k a (V 0)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hW : 12 ≤ δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  have hOne (b : Bool) : 0 < B b 0 := growingDensityPinnedBranchPrefactor_pos (by omega) r b
    hq.1 hδ hq.2 hW (X 0)
  have hDiff (b : Bool) : DifferentiableAt ℝ (B b) 0 :=
    differentiableAt_growingDensityPinnedBranchPrefactor_coordinate r b q y i 0
  have hBranch (b : Bool) : |deriv (B b) 0| ≤ 20*B b 0 := by
    have h := abs_growingDensityPartialDeriv_log_pinnedBranchPrefactor_le (by omega) r b hq.1
      hδ hq.2 hW y i
    rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y
      (differentiableAt_log_growingDensityPinnedBranchPrefactor_coordinate (by omega) r b hq.1
        hδ hq.2 hW y i 0)] at h
    change |deriv (fun t ↦ Real.log (B b t)) 0| ≤ _ at h
    rw [((hDiff b).hasDerivAt.log (hOne b).ne').deriv, abs_div, abs_of_pos (hOne b)] at h
    exact (div_le_iff₀ (hOne b)).mp h
  have hV := (differentiableAt_growingDensityIncrementTilt_coordinate r q y i 0).hasDerivAt
  have hVBound : |deriv V 0| ≤ 3*q := abs_deriv_growingDensityIncrementTilt_coordinate_le r hq.1 y i
  have hD : HasDerivAt (fun s ↦ growingDensityPinBetaMoment k 1 (V s))
      (w*I 2*deriv V 0) 0 :=
    (hasDerivAt_growingDensityPinBetaMoment k 1 (V 0)).comp (h := V) 0 hV
  have hT : HasDerivAt (fun s ↦ growingDensityPinBetaMoment k 0 (V s)-growingDensityPinBetaMoment k 1 (V s))
      (w*(I 1-I 2)*deriv V 0) 0 :=
    (hasDerivAt_growingDensityPinBetaMoment_sub_succ k 0 (V 0)).comp (h := V) 0 hV
  have hD₀ : 0 ≤ I 1 := (growingDensityPinBetaMoment_pos k 1 (V 0)).le
  have hD₂ : 0 ≤ I 2 := (growingDensityPinBetaMoment_pos k 2 (V 0)).le
  have hD₁ : I 2 ≤ I 1 := growingDensityPinBetaMoment_succ_le k 1 (V 0)
  have hT₀ : 0 ≤ I 0-I 1 := (growingDensityPinBetaMoment_sub_succ_pos k 0 (V 0)).le
  have hT₂ : 0 ≤ I 1-I 2 := (growingDensityPinBetaMoment_sub_succ_pos k 1 (V 0)).le
  have hT₁ : I 1-I 2 ≤ I 0-I 1 := growingDensityPinBetaMoment_sub_succ_le k 0 (V 0)
  have hTerm (b : Bool) {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hAA' : A' ≤ A) :
      |deriv (B b) 0*A+B b 0*(w*A'*deriv V 0)| ≤ (20+3*q*w)*(B b 0*A) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hA,abs_of_pos (hOne b),
      abs_of_nonneg hw,abs_of_nonneg hA']
    have h₁ := mul_le_mul_of_nonneg_right (hBranch b) hA
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hAA' hw) hVBound (abs_nonneg _) (mul_nonneg hw hA)) (hOne b).le
    linarith only [h₁,h₂]
  have hPD : HasDerivAt P _ 0 := ((hDiff false).hasDerivAt.mul hD).add ((hDiff true).hasDerivAt.mul hT)
  have hPos : 0 < P 0 := growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide (X 0)
  have hLog := hPD.log hPos.ne'
  rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y hLog.differentiableAt,
    hLog.deriv, abs_div, abs_of_pos hPos]
  apply (div_le_iff₀ hPos).mpr
  change |(deriv (B false) 0*I 1+B false 0*(w*I 2*deriv V 0))+
     (deriv (B true) 0*(I 0-I 1)+B true 0*(w*(I 1-I 2)*deriv V 0))| ≤ _
  change _ ≤ (20+3*q*w)*(B false 0*I 1+B true 0*(I 0-I 1))
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hTerm false hD₀ hD₂ hD₁) (hTerm true hT₀ hT₂ hT₁))

end NHBandPoisson
