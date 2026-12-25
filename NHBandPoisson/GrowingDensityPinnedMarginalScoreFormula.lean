module

public import NHBandPoisson.GrowingDensityPinnedClippedMoments

/-! The positive two-branch marginal gives an exact formula for its score. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def growingDensityPinnedBranchPrefactorScore (k : ℕ) {n : ℕ} (r : Fin (n+2))
    (b : Bool) (q : ℝ) (i : Fin (n+1)) (y : Fin (n+1) → ℝ) : ℝ :=
  growingDensityPartialDeriv i (fun x ↦ Real.log (growingDensityPinnedBranchPrefactor (k+2) r b q x)) y

def growingDensityPinnedTiltScore {n : ℕ} (r : Fin (n+2)) (q : ℝ)
    (i : Fin (n+1)) (y : Fin (n+1) → ℝ) : ℝ :=
  growingDensityPartialDeriv i (growingDensityIncrementTilt r q) y

theorem growingDensityPinnedMarginalScore_eq (k : ℕ) {n : ℕ} (r : Fin (n+2))
    {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*((k:ℝ)+2))
    (i : Fin (n+1)) (y : Fin (n+1) → ℝ) :
    let t := growingDensityIncrementTilt r q y
    let v := growingDensityPinnedBranchRatio k r q y
    let I (a : ℕ) := growingDensityPinBetaMoment k a t
    let Z := I 0+v*I 1
    let T := growingDensityPinnedBranchPrefactorScore k r true q i y
    let D := growingDensityPinnedBranchPrefactorScore k r false q i y
    let s := growingDensityPinnedTiltScore r q i y
    growingDensityPinnedMarginalScore k r q i y =
      T+((1+v)*I 1/Z)*(D-T)+(((k:ℝ)+2)*(I 1+v*I 2)/Z)*s := by
  intro t v I Z T D s
  let X (a : ℝ) := openPathCoordinateShift y i a
  let B (b : Bool) (a : ℝ) := growingDensityPinnedBranchPrefactor (k+2) r b q (X a)
  let V (a : ℝ) := growingDensityIncrementTilt r q (X a)
  let P (a : ℝ) := growingDensityPinnedMarginalPrefactor k r q (X a)
  let w := (k:ℝ)+2
  have hX : X 0=y := openPathCoordinateShift_zero y i
  have hWt : 12 ≤ δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  have hPos (b : Bool) : 0 < B b 0 :=
    growingDensityPinnedBranchPrefactor_pos (by omega) r b hq.1 hδ hq.2 hWt _
  have hBb (b : Bool) : HasDerivAt (B b) (deriv (B b) 0) 0 :=
    (differentiableAt_growingDensityPinnedBranchPrefactor_coordinate r b q y i 0).hasDerivAt
  have hBV (b : Bool) : deriv (B b) 0 = B b 0*growingDensityPinnedBranchPrefactorScore k r b q i y := by
    unfold growingDensityPinnedBranchPrefactorScore
    rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y ((hBb b).log (hPos b).ne').differentiableAt]
    change _ = B b 0*deriv (fun a ↦ Real.log (B b a)) 0
    rw [((hBb b).log (hPos b).ne').deriv]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hPos b).ne']
  have hVa : V 0=t := congrArg (growingDensityIncrementTilt r q) hX
  have hV : HasDerivAt V s 0 := by
    unfold s growingDensityPinnedTiltScore
    have h := differentiableAt_growingDensityIncrementTilt_coordinate r q y i 0
    rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y h]
    exact h.hasDerivAt
  have hD : HasDerivAt (fun a ↦ growingDensityPinBetaMoment k 1 (V a)) (w*I 2*s) 0 := by
    simpa [hVa, I, w, Function.comp_def] using
      (hasDerivAt_growingDensityPinBetaMoment k 1 (V 0)).comp (h:=V) 0 hV
  have hT : HasDerivAt (fun a ↦ growingDensityPinBetaMoment k 0 (V a)-
      growingDensityPinBetaMoment k 1 (V a)) (w*(I 1-I 2)*s) 0 := by
    simpa [hVa, I, w, Function.comp_def] using
      (hasDerivAt_growingDensityPinBetaMoment_sub_succ k 0 (V 0)).comp (h:=V) 0 hV
  have hDeriv : HasDerivAt P ((deriv (B false) 0*I 1+B false 0*(w*I 2*s))+
      (deriv (B true) 0*(I 0-I 1)+B true 0*(w*(I 1-I 2)*s))) 0 := by
    have hd := ((hBb false).mul hD).add ((hBb true).mul hT)
    have he : (B false*(fun a ↦ growingDensityPinBetaMoment k 1 (V a))+
        B true*(fun a ↦ growingDensityPinBetaMoment k 0 (V a)-
          growingDensityPinBetaMoment k 1 (V a))) = P := by
      funext a
      rfl
    rw [he] at hd
    simpa only [I, hVa] using hd
  have hP : 0 < P 0 := growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide _
  have hPZ : P 0=B true 0*Z := by
    unfold P growingDensityPinnedMarginalPrefactor
    change growingDensityBetaBranchIntegral k (B false 0) (B true 0) (V 0) = _
    rw [growingDensityBetaBranchIntegral_eq k _ _ _ (hPos true).ne', hVa]
    have hv : B false 0/B true 0-1=v := by
      unfold B v growingDensityPinnedBranchRatio
      rw [hX]
    rw [hv]
  have hZ : 0 < Z := pos_of_mul_pos_right (hPZ ▸ hP) (hPos true).le
  have hB : B false 0=B true 0*(1+v) := by
    have hv : 1+v=B false 0/B true 0 := by
      unfold v growingDensityPinnedBranchRatio B
      rw [hX]
      ring
    rw [hv, ← mul_div_assoc, mul_div_cancel_left₀ _ (hPos true).ne']
  have h := hDeriv.log hP.ne'
  unfold growingDensityPinnedMarginalScore
  rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y h.differentiableAt, h.deriv]
  change ((deriv (B false) 0*I 1+B false 0*(w*I 2*s))+
    (deriv (B true) 0*(I 0-I 1)+B true 0*(w*(I 1-I 2)*s)))/P 0 = _
  rw [hPZ, hBV false, hBV true, hB]
  change ((B true 0*(1+v)*D*I 1+B true 0*(1+v)*(w*I 2*s))+
    (B true 0*T*(I 0-I 1)+B true 0*(w*(I 1-I 2)*s)))/(B true 0*Z) = _
  field_simp [(hPos true).ne', hZ.ne']
  ring

end NHBandPoisson
