module

public import NHBandPoisson.PinnedVectorMomentSums

/-! The normalized diagonal is bounded and has simultaneous decay
from the pin and from a cut in its fractional moments. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {W ℓ : ℕ}

theorem lintegral_normalizedPinnedOuterProduct_diag_spatial_le
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r : Ω → BandVector W ℓ)
    (a x : Site W ℓ) (ha : R a.1 a.1) (hl : ∀ ω, l ω a=1) (hr : ∀ ω, r ω a=1)
    (hlx : Measurable (fun ω ↦ l ω x)) (hrx : Measurable (fun ω ↦ r ω x))
    {q : ℝ} (hq : 0≤q) (D : ℝ≥0∞)
    (hL : (∫⁻ ω, scalarSquarePower q (l ω x) ∂μ)≤D)
    (hR : (∫⁻ ω, scalarSquarePower q (r ω x) ∂μ)≤D) :
    (∫⁻ ω, scalarSquarePower (q/2) (normalizedPinnedOuterProduct R (l ω) (r ω) x x) ∂μ)≤D := by
  refine (lintegral_scalarSquarePower_normalizedPinnedOuterProduct_diag_le μ R l r a x ha hl hr hlx hrx hq).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hL (by norm_num : (0:ℝ)≤1/2))
    (ENNReal.rpow_le_rpow hR (by norm_num : (0:ℝ)≤1/2))).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg (1/2 : ℝ) (1/2 : ℝ) (by norm_num) (by norm_num),
    show (1/2 : ℝ)+1/2=1 by norm_num,ENNReal.rpow_one]

set_option maxHeartbeats 550000 in
theorem lintegral_normalizedPinnedOuterProduct_diag_sub_spatialCut_le
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r l' r' : Ω → BandVector W ℓ)
    (a x : Site W ℓ) (ha : R a.1 a.1)
    (hl : ∀ ω, l ω a=1) (hr : ∀ ω, r ω a=1) (hl' : ∀ ω, l' ω a=1) (hr' : ∀ ω, r' ω a=1)
    (hL : ∀ i, Measurable (fun ω ↦ l ω i)) (hR : ∀ i, Measurable (fun ω ↦ r ω i))
    (hL' : ∀ i, Measurable (fun ω ↦ l' ω i)) (hR' : ∀ i, Measurable (fun ω ↦ r' ω i))
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (P h t K : ℝ) (hP : 1≤P) (ht : 0≤t) (hK : 1≤K) (d : Site W ℓ → ℕ)
    (hSum : (∑ i, Real.exp (-(t/4)*(d i : ℝ)))≤K)
    (hLSp : ∀ i, (∫⁻ ω, scalarSquarePower q (l ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hRSp : ∀ i, (∫⁻ ω, scalarSquarePower q (r ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hLSp' : ∀ i, (∫⁻ ω, scalarSquarePower q (l' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hRSp' : ∀ i, (∫⁻ ω, scalarSquarePower q (r' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hDL : ∀ i, (∫⁻ ω, scalarSquarePower q (l ω i-l' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-h)))
    (hDR : ∀ i, (∫⁻ ω, scalarSquarePower q (r ω i-r' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-h))) :
    (∫⁻ ω, scalarSquarePower (q/2) (normalizedPinnedOuterProduct R (l ω) (r ω) x x
      -normalizedPinnedOuterProduct R (l' ω) (r' ω) x x) ∂μ)≤
      ENNReal.ofReal (16*P^4*K^2*Real.exp (-h/8-(t/2)*(d x : ℝ))) := by
  let D := ENNReal.ofReal (2*P^2*K*Real.exp (-h/4))
  let T := ENNReal.ofReal (P*K)
  let C := 8*P^3*K^2
  let A (ω : Ω) := normalizedPinnedOuterProduct R (l ω) (r ω) x x
  let B (ω : Ω) := normalizedPinnedOuterProduct R (l' ω) (r' ω) x x
  have hA : Measurable A :=
    (measurable_normalizedPinnedOuterProduct R l r hL hR).eval_matrix (i := x) (j := x)
  have hDLsum : sumRootCoordinateMoment μ q (fun ω i ↦ l ω i-l' ω i)≤D :=
    sumRootCoordinateMoment_sub_le_of_spatial μ l l' hL hq hq' P h t K hP d hSum hLSp hLSp' hDL
  have hDRsum : sumRootCoordinateMoment μ q (fun ω i ↦ r ω i-r' ω i)≤D :=
    sumRootCoordinateMoment_sub_le_of_spatial μ r r' hR hq hq' P h t K hP d hSum hRSp hRSp' hDR
  have hRsum : sumRootCoordinateMoment μ q r≤T :=
    sumRootCoordinateMoment_le_of_spatial μ r q P t K hP ht d hSum hRSp
  have hLsum : sumRootCoordinateMoment μ q l'≤T :=
    sumRootCoordinateMoment_le_of_spatial μ l' q P t K hP ht d hSum hLSp'
  have hTwo : ENNReal.ofReal ((2:ℝ)^q)≤ENNReal.ofReal 2 :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le (by norm_num) (by linarith))
  have hI : (∫⁻ ω, scalarSquarePower (q/2) (A ω-B ω) ∂μ)≤ENNReal.ofReal (C*Real.exp (-h/4)) := by
    refine (lintegral_scalarSquarePower_normalizedPinnedOuterProduct_diag_sub_le μ R l r l' r' a x
      ha hl hr hl' hr' hL hR hL' hR' hq (by linarith)).trans ?_
    refine (mul_le_mul' hTwo (add_le_add (mul_le_mul' hDLsum hRsum) (mul_le_mul' hLsum hDRsum))).trans_eq ?_
    unfold D T
    rw [← ENNReal.ofReal_mul (by positivity : 0≤2*P^2*K*Real.exp (-h/4)),
      ← ENNReal.ofReal_mul (by positivity : 0≤P*K),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    unfold C
    ring
  let E := ENNReal.ofReal (P*Real.exp (-t*(d x : ℝ)))
  have hAe : (∫⁻ ω, scalarSquarePower (q/2) (A ω) ∂μ)≤E :=
    lintegral_normalizedPinnedOuterProduct_diag_spatial_le μ R l r a x ha hl hr (hL x) (hR x) hq.le E
      (hLSp x) (hRSp x)
  have hBe : (∫⁻ ω, scalarSquarePower (q/2) (B ω) ∂μ)≤E :=
    lintegral_normalizedPinnedOuterProduct_diag_spatial_le μ R l' r' a x ha hl' hr' (hL' x) (hR' x) hq.le E
      (hLSp' x) (hRSp' x)
  have hTail : (∫⁻ ω, scalarSquarePower (q/2) (A ω-B ω) ∂μ)≤ENNReal.ofReal (2*P*Real.exp (-t*(d x : ℝ))) := by
    refine (lintegral_scalarSquarePower_sub_le_add μ A B hA (by positivity) (by linarith)).trans
      ((add_le_add hAe hBe).trans_eq ?_)
    unfold E
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hC : 1≤C := by
    unfold C
    have h1P : 1≤P^3 := one_le_pow₀ hP
    have h1K : 1≤K^2 := one_le_pow₀ hK
    calc
      _ ≤ (8*1*1:ℝ) := by norm_num
      _ ≤ _ := by gcongr
  refine (expEnvelope_two_bounds hC (by linarith : 1≤2*P) hI hTail).trans_eq ?_
  congr 1
  rw [show (-h/4)/2+(-t*(d x : ℝ))/2= -h/8-(t/2)*(d x : ℝ) by ring]
  unfold C
  ring

end NHBandPoisson
