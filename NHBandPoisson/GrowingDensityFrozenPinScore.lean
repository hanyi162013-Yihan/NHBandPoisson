module

public import NHBandPoisson.KernelInteriorTransfer

/-! Explicit frozen root corrections to the two incident score
coefficients in the growing-width density expansion. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def growingDensityFrozenPinRootReadout (q x y : ℝ) : ℝ :=
  let D := neighborhoodRatio x y
  Real.log D + (3*q/D)/(1-q)

private theorem hasDerivAt_growingDensityFrozenPinRootReadout_aux {q : ℝ} {d : ℝ} {D : ℝ → ℝ}
    (hD : HasDerivAt D d 0) (h0 : D 0 = 3) (hq : q ≠ 1) :
    HasDerivAt (fun t ↦ Real.log (D t) + (3*q/(D t))/(1-q))
      (d*(1-2*q)/(3*(1-q))) 0 := by
  have h3 : D 0 ≠ 0 := by rw [h0]; norm_num
  have hw : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have h := (hD.log h3).fun_add (((hasDerivAt_const 0 (3*q)).div hD h3).div_const (1-q))
  convert h using 1
  rw [h0]
  field_simp [hw]
  ring

theorem hasDerivAt_growingDensityFrozenPinRootReadout_left {q : ℝ} (hq : q ≠ 1) :
    HasDerivAt (fun t ↦ growingDensityFrozenPinRootReadout q t 0)
      ((2*q-1)/(3*(1-q))) 0 := by
  have hLeft : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).neg.exp)
  have hD : HasDerivAt (fun t ↦ neighborhoodRatio t 0) (-1) 0 := by
    unfold neighborhoodRatio
    simpa using ((hLeft.const_add (1:ℝ)).add_const (1:ℝ))
  have h := hasDerivAt_growingDensityFrozenPinRootReadout_aux hD
    (by norm_num [neighborhoodRatio]) hq
  unfold growingDensityFrozenPinRootReadout
  convert h using 1
  ring

theorem hasDerivAt_growingDensityFrozenPinRootReadout_right {q : ℝ} (hq : q ≠ 1) :
    HasDerivAt (fun t ↦ growingDensityFrozenPinRootReadout q 0 t)
      ((1-2*q)/(3*(1-q))) 0 := by
  have hRight : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hD : HasDerivAt (fun t ↦ neighborhoodRatio 0 t) 1 0 := by
    unfold neighborhoodRatio
    simpa using hRight.const_add (2:ℝ)
  simpa only [one_mul,growingDensityFrozenPinRootReadout] using hasDerivAt_growingDensityFrozenPinRootReadout_aux hD
    (by norm_num [neighborhoodRatio]) hq

/-- The frozen slope of the mass prefactor with the correction at the
two bonds incident to the pin. The left bond has offset `-1`. -/
def growingDensityFrozenPinScoreCoefficient (j : ℤ) (q : ℝ) : ℝ :=
  (if j<0 then (1/2:ℝ) else -(1/2)) +
    if j = -1 then (2*q-1)/(3*(1-q))
      else if j=0 then (1-2*q)/(3*(1-q)) else 0

theorem hasDerivAt_growingDensityFrozenPinScoreCoefficient (j : ℤ) {q : ℝ} (hq : q ≠ 1) :
    HasDerivAt (growingDensityFrozenPinScoreCoefficient j)
      (if j = -1 then 1/(3*(1-q)^2) else if j=0 then -(1/(3*(1-q)^2)) else 0) q := by
  have hw : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hN : HasDerivAt (fun t : ℝ ↦ 2*t-1) 2 q := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id q).const_mul (2:ℝ)).sub_const (1:ℝ)
  have hD : HasDerivAt (fun t : ℝ ↦ 3*(1-t)) (-3) q := by
    convert ((hasDerivAt_id q).const_sub (1:ℝ)).const_mul (3:ℝ) using 1 <;> norm_num
  have hm : HasDerivAt (fun t : ℝ ↦ (2*t-1)/(3*(1-t))) (1/(3*(1-q)^2)) q := by
    convert hN.div hD (mul_ne_zero (by norm_num) hw) using 1
    field_simp [hw]
    ring
  let c : ℝ := if j<0 then 1/2 else -(1/2)
  by_cases hLeft : j = -1
  · convert hm.const_add c using 1
    · funext t; simp [growingDensityFrozenPinScoreCoefficient,c,hLeft]
    · simp [hLeft]
  · by_cases hRight : j = 0
    · have hEq : (fun t : ℝ ↦ -( (2*t-1)/(3*(1-t)))) = fun t ↦ (1-2*t)/(3*(1-t)) := by
        funext t
        rw [← neg_div]
        congr 1
        ring
      have hNeg := hm.neg
      change HasDerivAt (fun t : ℝ ↦ -((2*t-1)/(3*(1-t)))) (-(1/(3*(1-q)^2))) q at hNeg
      rw [hEq] at hNeg
      convert hNeg.const_add c using 1
      · funext t; simp [growingDensityFrozenPinScoreCoefficient,c,hRight]
      · simp [hRight]
    · convert hasDerivAt_const q c using 1
      · funext t; simp [growingDensityFrozenPinScoreCoefficient,c,hLeft,hRight]
      · simp [hLeft,hRight]

theorem abs_growingDensityFrozenPinScoreCoefficient_add_deriv_le {Q : ℝ} (hQ₁ : Q < 1)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) Q) (j : ℤ) :
    |growingDensityFrozenPinScoreCoefficient j q| +
      |deriv (growingDensityFrozenPinScoreCoefficient j) q| ≤
        1/2+1/(3*(1-Q))+1/(3*(1-Q)^2) := by
  have hq₁ : q < 1 := hq.2.trans_lt hQ₁
  have hD : 0 < 3*(1-q) := by positivity [sub_pos.mpr hq₁]
  have hQ : 0 < 3*(1-Q) := by positivity [sub_pos.mpr hQ₁]
  have hD2 : 0 < 3*(1-q)^2 := by positivity [sub_pos.mpr hq₁]
  have hQ2 : 0 < 3*(1-Q)^2 := by positivity [sub_pos.mpr hQ₁]
  have hNum : |2*q-1| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1],by linarith⟩
  have hRatio : |(2*q-1)/(3*(1-q))| ≤ 1/(3*(1-Q)) := by
    rw [abs_div,abs_of_pos hD]
    exact (div_le_div_of_nonneg_right hNum hD.le).trans
      ((div_le_div_iff_of_pos_left zero_lt_one hD hQ).mpr (by linarith [hq.2]))
  have hRatio' : |(1-2*q)/(3*(1-q))| ≤ 1/(3*(1-Q)) := by
    rw [show (1-2*q)/(3*(1-q))= -((2*q-1)/(3*(1-q))) by rw [← neg_div]; congr 1; ring,abs_neg]
    exact hRatio
  have hSq : (1-Q)^2 ≤ (1-q)^2 := by
    exact pow_le_pow_left₀ (sub_nonneg.mpr hQ₁.le) (by linarith [hq.2]) 2
  have hDeriv : 1/(3*(1-q)^2) ≤ 1/(3*(1-Q)^2) :=
    (div_le_div_iff_of_pos_left zero_lt_one hD2 hQ2).mpr (mul_le_mul_of_nonneg_left hSq (by norm_num))
  have hC : |(if j<0 then (1/2:ℝ) else -(1/2))|=1/2 := by split_ifs <;> norm_num
  have hScore : |growingDensityFrozenPinScoreCoefficient j q| ≤ 1/2+1/(3*(1-Q)) := by
    unfold growingDensityFrozenPinScoreCoefficient
    apply (abs_add_le _ _).trans
    rw [hC]
    apply add_le_add_right
    split_ifs
    · exact hRatio
    · exact hRatio'
    · rw [abs_zero]; positivity
  have hSl : |deriv (growingDensityFrozenPinScoreCoefficient j) q| ≤ 1/(3*(1-Q)^2) := by
    rw [(hasDerivAt_growingDensityFrozenPinScoreCoefficient j hq₁.ne).deriv]
    split_ifs <;> simp only [abs_neg,abs_of_pos (one_div_pos.mpr hD2),abs_zero]
    · exact hDeriv
    · exact hDeriv
    · positivity
  exact add_le_add hScore hSl

end NHBandPoisson
