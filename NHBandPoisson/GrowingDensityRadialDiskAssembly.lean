module

public import NHBandPoisson.GrowingDensityRadialMomentPolynomial

/-! Averaging the local radial expansion over the increment law, with
explicit error contributions from the moment estimates and the bad set. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

private theorem abs_radialRational_sub_le {q t δ : ℝ}
    (hδ : 0<δ) (hq : 0≤q) (ht : 0≤t) (hqδ : q≤1-δ) (htδ : t≤1-δ) :
    |t^2/(1-t)-q^2/(1-q)|≤(2/δ^2)*|t-q| := by
  have hq₁ : 0<1-q := by linarith
  have ht₁ : 0<1-t := by linarith
  have hEq : t^2/(1-t)-q^2/(1-q)=((t-q)*(t+q-t*q))/((1-t)*(1-q)) := by
    field_simp [hq₁.ne',ht₁.ne']
    ring
  have hnum₀ : 0≤t+q-t*q := by
    rw [show t+q-t*q=t*(1-q)+q by ring]
    positivity
  have hnum : t+q-t*q≤2 := by nlinarith [mul_nonneg ht hq]
  have hden : δ^2≤(1-t)*(1-q) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) hδ.le ht₁.le
  rw [hEq,abs_div,abs_mul,abs_of_nonneg hnum₀,abs_of_nonneg (mul_nonneg ht₁.le hq₁.le)]
  calc
    _ ≤ (|t-q| * 2)/((1-t)*(1-q)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (abs_nonneg _)) (by positivity)
    _ ≤ (|t-q| * 2)/δ^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring

private theorem growingDensityRadialMomentPolynomial_abs_le {q W δ v a b M : ℝ}
    (hq : 0≤q) (hqδ : q≤1-δ) (hδ : 0<δ) (hW : 1≤W)
    (hv : |v|≤M) (ha : |a|≤2) (hb : |b|≤2) :
    |growingDensityRadialMomentPolynomial q W v a b|≤q*(4+M+1/δ) := by
  have hq₁ : q≤1 := by linarith
  have hqB : 0<1-q := by linarith
  have hW' : 0<W := zero_lt_one.trans_le hW
  have hRatio : q^2/(1-q)≤q/δ := by
    calc
      _ ≤ (q*1)/(1-q) := div_le_div_of_nonneg_right
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hq₁ hq) hqB.le
      _ ≤ _ := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left hq hδ (by linarith)
  have hC : |(q*v-q^2/(1-q))/W|≤q*(M+1/δ) := by
    rw [abs_div,abs_of_nonneg hW'.le]
    apply (div_le_self (abs_nonneg _) hW).trans
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hq,abs_of_nonneg (by positivity : 0≤q^2/(1-q))]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv hq) hRatio).trans_eq (by ring)
  unfold growingDensityRadialMomentPolynomial
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) hC |>.trans ?_)
  rw [abs_of_nonneg hq]
  have hL := abs_growingDensityTiltLinear_le hq ha hb
  have hQ := abs_growingDensityTiltQuadratic_le hq (by norm_num) ha hb
  linarith

private theorem growingDensityRadial_local_error {q W δ v v₀ a b t R η C D M σ : ℝ}
    (hq : 0≤q) (hqδ : q≤1-δ) (hδ : 0<δ) (hW : 0<W)
    (ht : 0≤t) (htδ : t≤1-δ) (htq : t≤3*q)
    (hη : 0≤η) (hC : 0≤C) (hD : 0≤D)
    (hv₀ : |v₀|≤M) (hv : |v-v₀|≤σ)
    (hNear : |t-q|≤(C+1)*q*η)
    (hTaylor : |t-q-growingDensityTiltLinear q a b-growingDensityTiltQuadratic q a b|≤C*q*η^3)
    (hBeta : |R-(t+(t*v-t^2/(1-t))/W)|≤D*t/W^2) :
    |R-growingDensityRadialMomentPolynomial q W v₀ a b|≤
      q*(C*η^3+3*D/W^2+((C+1)*(M+2/δ^2)*η+3*σ)/W) := by
  have hProd : |t*v-q*v₀|≤(C+1)*q*η*M+3*q*σ := by
    rw [show t*v-q*v₀=(t-q)*v₀+t*(v-v₀) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ht]
    exact add_le_add (mul_le_mul hNear hv₀ (abs_nonneg _) (by positivity))
      (mul_le_mul htq hv (abs_nonneg _) (by positivity))
  have hRat := (abs_radialRational_sub_le hδ hq ht hqδ htδ).trans
    (mul_le_mul_of_nonneg_left hNear (by positivity : 0≤2/δ^2))
  have hBeta' := hBeta.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htq hD)
    (sq_nonneg W))
  let A := R-(t+(t*v-t^2/(1-t))/W)
  let B := t-q-growingDensityTiltLinear q a b-growingDensityTiltQuadratic q a b
  let E := (t*v-q*v₀)-(t^2/(1-t)-q^2/(1-q))
  have hEq : R-growingDensityRadialMomentPolynomial q W v₀ a b = A+B+E/W := by
    unfold A B E growingDensityRadialMomentPolynomial
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  rw [abs_div,abs_of_nonneg hW.le]
  have hE : |E|≤(C+1)*q*η*M+3*q*σ+(2/δ^2)*((C+1)*q*η) :=
    (abs_sub _ _).trans (add_le_add hProd hRat)
  exact (add_le_add (add_le_add hBeta' hTaylor)
    (div_le_div_of_nonneg_right hE hW.le)).trans_eq (by ring)

set_option maxHeartbeats 1700000 in
/-- Integrate the conditional beta response and use the clipped moment
estimates. The reference disk error and the tail probability remain explicit. -/
theorem exists_growingDensityRadialDisk_expansion_error :
    ∃ C ≥ (0:ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      {q W δ η D M σ εMean εCov eDisk F v₀ ml mr Gll Glr Grr : ℝ}
      (_ : 0≤q) (_ : q≤1-δ) (_ : 0<δ) (_ : 1≤W)
      (_ : 0≤η) (_ : η≤1) (_ : 0≤D) (_ : 0≤M) (_ : 0≤σ)
      (_ : |v₀|≤M)
      (Y : ℤ→Ω→ℝ) (l r : ℤ) (_ : ∀ j, Measurable (Y j)) (_ : ∀ j x, |Y j x|≤2)
      (good : Set Ω) (_ : MeasurableSet good)
      (_ : ∀ x∈good, |Y l x|≤η ∧ |Y r x|≤η)
      (t v R : Ω→ℝ) (_ : Measurable R) (_ : ∀ x, |R x|≤3*W*q)
      (_ : ∀ x∈good, t x=growingDensityLocalTilt q (Y l x) (Y r x) 1)
      (_ : ∀ x∈good, t x≤1-δ)
      (_ : ∀ x∈good, |v x-v₀|≤σ)
      (_ : ∀ x∈good, |R x-(t x+(t x*v x-(t x)^2/(1-t x))/W)|≤D*t x/W^2)
      (_ : |F-(∫ x,R x ∂μ)|≤eDisk)
      (_ : |growingDensityClippedMean μ W Y l-ml|≤εMean)
      (_ : |growingDensityClippedMean μ W Y r-mr|≤εMean)
      (_ : |growingDensityClippedSecondMoment μ W Y l l-Gll|≤εCov)
      (_ : |growingDensityClippedSecondMoment μ W Y l r-Glr|≤εCov)
      (_ : |growingDensityClippedSecondMoment μ W Y r r-Grr|≤εCov),
      |F-(q+growingDensityRadialMomentCorrection q v₀ ml mr Gll Glr Grr/W)|≤
        eDisk+q*(C*η^3+3*D/W^2+((C+1)*(M+2/δ^2)*η+3*σ)/W)+
          q*(3*W+4+M+1/δ)*μ.real goodᶜ+(q/W)*((2/3)*εMean+(1/3)*εCov) := by
  obtain ⟨C,hC,hTaylor⟩ := exists_growingDensityLocalTilt_taylor_error
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ q W δ η D M σ εMean εCov eDisk F v₀ ml mr Gll Glr Grr
    hq hqδ hδ hW hη hη₁ hD hM hσ hv₀ Y l r hYm hY good hGood hBox t v R hRm hR
    hTilt hMargin hPref hBeta hDisk hMeanl hMeanr hCovll hCovlr hCovrr
  let P (x : Ω) := growingDensityRadialMomentPolynomial q W v₀ (Y l x) (Y r x)
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hPm : Measurable P := by
    unfold P growingDensityRadialMomentPolynomial growingDensityTiltLinear growingDensityTiltQuadratic
    fun_prop
  have hP (x : Ω) : |P x|≤q*(4+M+1/δ) :=
    growingDensityRadialMomentPolynomial_abs_le hq hqδ hδ hW hv₀ (hY l x) (hY r x)
  have hRI := growingDensity_integrable_of_abs_bound μ hRm hR
  have hPI := growingDensity_integrable_of_abs_bound μ hPm hP
  have hLocal (x : Ω) (hx : x∈good) :
      |R x-P x|≤q*(C*η^3+3*D/W^2+((C+1)*(M+2/δ^2)*η+3*σ)/W) := by
    have ⟨hl,hr⟩ := hBox x hx
    obtain ⟨ha,hb⟩ := hTaylor q (Y l x) (Y r x) η hq hη hη₁ hl hr
    obtain ⟨ht₀,htq⟩ := growingDensityLocalTilt_nonneg_and_le hq (Y l x) (Y r x)
    rw [← hTilt x hx] at ha hb ht₀ htq
    exact growingDensityRadial_local_error hq hqδ hδ hW₀ ht₀ (hMargin x hx) htq
      hη hC hD hv₀ (hPref x hx) ha hb (hBeta x hx)
  have hGlobal (x : Ω) : |R x-P x|≤q*(3*W+4+M+1/δ) :=
    (abs_sub _ _).trans ((add_le_add (hR x) (hP x)).trans_eq (by ring))
  have hRP := growingDensity_abs_integral_le_good_bad μ hGood (hRI.sub hPI)
    (by positivity) (by positivity) hLocal hGlobal
  rw [integral_sub' hRI hPI] at hRP
  have hPInt := growingDensityRadialMomentPolynomial_integral μ hW₀.ne' q v₀ Y l r hYm hY
  change (∫ x,P x ∂μ)=_ at hPInt
  let target := q+growingDensityRadialMomentCorrection q v₀ ml mr Gll Glr Grr/W
  have hFinal : |(∫ x,P x ∂μ)-target|≤(q/W)*((2/3)*εMean+(1/3)*εCov) := by
    rw [hPInt]
    dsimp only [target]
    rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_nonneg hW₀.le]
    exact (div_le_div_of_nonneg_right
      (abs_growingDensityRadialMomentCorrection_sub_le hq hMeanl hMeanr hCovll hCovlr hCovrr)
      hW₀.le).trans_eq (by ring)
  change |F-target|≤_
  rw [show F-target=(F-(∫ x,R x ∂μ))+
    ((∫ x,R x ∂μ)-(∫ x,P x ∂μ))+((∫ x,P x ∂μ)-target) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hDisk hRP)) hFinal
    |>.trans_eq (by ring))

end NHBandPoisson
