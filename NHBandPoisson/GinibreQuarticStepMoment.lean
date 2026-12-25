module

public import NHBandPoisson.GinibreQuarticStepError

/-! A Gaussian upper bound on the retained chart controls the one-step exponential moment. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "U" => ComplexUnitary (Fin k)

def ginibreQuarticStepExponent (W C δ : ℝ) (u : U) : ℝ :=
  if ginibreAngularStepEnergy u≤δ then
    C*(W*(ginibreAngularStepEnergy u)^2+ginibreAngularStepEnergy u)
  else 0

theorem ginibreQuarticStepExponent_nonneg (W C δ : ℝ) (hW : 0≤W) (hC : 0≤C) (u : U) :
    0≤ginibreQuarticStepExponent W C δ u := by
  unfold ginibreQuarticStepExponent
  split_ifs
  · have := ginibreAngularStepEnergy_nonneg u
    positivity
  · exact le_rfl

theorem measurable_ginibreQuarticStepExponent (W C δ : ℝ) :
    Measurable (ginibreQuarticStepExponent (k:=k) W C δ) := by
  have h := measurable_ginibreAngularStepEnergy (k:=k)
  exact Measurable.ite (measurableSet_le h measurable_const)
    (measurable_const.mul ((measurable_const.mul (h.pow_const 2)).add h)) measurable_const

theorem exists_lintegral_ginibreQuarticStepMoment_le
    (hk : 0<k) {c C A : ℝ} (hc : 0<c) (hC : 0<C) (hA : 0<A) :
    ∃ K W₀ δ : ℝ, 0<K ∧ 0<W₀ ∧ 0<δ ∧
      ∀ W≥W₀, ∀ f : U → ℝ≥0∞, Measurable f →
        (∀ u : U, ginibreAngularStepEnergy u≤δ →
          f u≤ENNReal.ofReal (A*W^(((k*k:ℕ):ℝ)/2))*ginibreHaarAngularStep (c*W) u) →
        (∫⁻ u, ENNReal.ofReal (Real.exp (ginibreQuarticStepExponent W C δ u)-1)
          ∂(complexUnitaryHaar (Fin k)).withDensity f) ≤ ENNReal.ofReal (K/W) := by
  let q := ((k*k:ℕ):ℝ)/2
  let a := c/4
  let D := C*(2/a^2+1/a)
  let G := (20*(k:ℝ)^3)^(k*k)*Real.Gamma (q+1)
  let W₀ := C/a
  let δ := a/C
  let K := A*D*G*a^(-q)
  have ha : 0<a := by dsimp [a]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hG : 0<G := by dsimp [G,q]; positivity
  have hW₀ : 0<W₀ := div_pos hC ha
  have hδ : 0<δ := div_pos ha hC
  refine ⟨K,W₀,δ,by dsimp [K]; positivity,hW₀,hδ,fun W hW₁ f hf hBound ↦ ?_⟩
  have hW : 0<W := hW₀.trans_le hW₁
  have hW' : C≤W*c/4 := by
    have h := (div_le_iff₀ ha).mp hW₁
    dsimp only [a] at h
    nlinarith only [h]
  let μ := complexUnitaryHaar (Fin k)
  let v := ginibreQuarticStepExponent (k:=k) W C δ
  let fErr (u : U) := ENNReal.ofReal (Real.exp (v u)-1)
  have hMeas : Measurable fErr := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp (measurable_ginibreQuarticStepExponent W C δ)).sub measurable_const)
  change (∫⁻ u, fErr u ∂μ.withDensity f) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hMeas]
  have hPt (u : U) :
      f u*fErr u≤ENNReal.ofReal (A*W^q*(D/W))*ginibreHaarAngularStep (a*W) u := by
    let S := ginibreAngularStepEnergy u
    have hS : 0≤S := ginibreAngularStepEnergy_nonneg u
    by_cases hδ' : S≤δ
    · have hS' : C*S≤c/4 := by
        have h := (le_div_iff₀ hC).mp hδ'
        rw [mul_comm] at h
        exact h
      have hExp := ginibre_exp_quartic_error_mul_gaussian_le hc hC hW hS hS' hW'
      have hV : v u=C*(W*S^2+S) := ite_eq_left hδ'
      have hCoeff : (C/W)*(2/(c/4)^2+1/(c/4))=D/W := by
        dsimp only [D,a]
        ring
      rw [hCoeff] at hExp
      have hErr : fErr u*ginibreHaarAngularStep (c*W) u ≤
          ENNReal.ofReal (D/W)*ginibreHaarAngularStep (a*W) u := by
        unfold fErr ginibreHaarAngularStep
        rw [hV,← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_exp (by positivity))),
          ← ENNReal.ofReal_mul (by positivity : 0≤D/W)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [S,a,neg_mul] using hExp
      calc
        _ ≤ (ENNReal.ofReal (A*W^q)*ginibreHaarAngularStep (c*W) u)*fErr u :=
          mul_le_mul_left (hBound u hδ') _
        _ = ENNReal.ofReal (A*W^q)*(fErr u*ginibreHaarAngularStep (c*W) u) := by ac_rfl
        _ ≤ ENNReal.ofReal (A*W^q)*(ENNReal.ofReal (D/W)*ginibreHaarAngularStep (a*W) u) :=
          mul_le_mul_right hErr _
        _ = _ := by rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    · have hV : v u=0 := ite_eq_right hδ'
      simp [fErr,hV]
  have hGauss := lintegral_ginibreHaarAngularStep_le (k:=k) hk (mul_pos ha hW)
  have hP : W^q>0 := Real.rpow_pos_of_pos hW _
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (A*W^q*(D/W))*ginibreHaarAngularStep (a*W) u ∂μ :=
      lintegral_mono hPt
    _ ≤ ENNReal.ofReal (A*W^q*(D/W))*ENNReal.ofReal (G*(a*W)^(-q)) := by
      rw [lintegral_const_mul _ (measurable_ginibreHaarAngularStep _)]
      exact mul_le_mul_right hGauss _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow ha.le hW.le,Real.rpow_neg hW.le]
      unfold K
      calc
        _ = (A*D*G*a^(-q)/W)*(W^q*(W^q)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hP.ne',mul_one]

end NHBandPoisson
