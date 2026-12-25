module

public import NHBandPoisson.CrossoverSchurPinMixedPrecision
public import NHBandPoisson.CrossoverSchurPinOrbitalMass
public import NHBandPoisson.CrossoverPositiveFrameUnitary

/-! Full-plane Haar-averaged Schur mass on a finite ring. Its loss
depends only on the unmarked log determinant action per site. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I

private theorem finite_site_nonneg {F S : M} (hF : F.PosDef) (hS : S.PosDef) (z w v : ℂ) :
    0 ≤ crossoverRankTwoSiteSchurCost F S z w v := by
  have ha := (Complex.pos_iff.mp (hF.diag_pos (i:=0))).1
  have hb := (Complex.pos_iff.mp (hS.diag_pos (i:=0))).1
  have hf := (Complex.pos_iff.mp hF.det_pos).1
  have hs := (Complex.pos_iff.mp hS.det_pos).1
  unfold crossoverRankTwoSiteSchurCost
  exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg ha.le hb.le) (Complex.normSq_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg hf.le hb.le) (mul_nonneg ha.le hs.le)) (Complex.normSq_nonneg _)))
    (mul_nonneg (div_nonneg (mul_nonneg ha.le hb.le) hs.le) (Complex.normSq_nonneg _))

theorem lintegral_pin_crossoverSchurMassCost_rotated_scaled_le (F : J → M) (hF : ∀ i, (F i).PosDef)
    (u : U) (z w : ℂ) {θ : ℝ} (hθ : 0 < θ) :
    let S := frameMassThreePointAverage (finRotate (l+1)) F
    let n := ((l+1:ℕ):ℝ)
    (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-(θ*(ginibreSchurMassCost F (crossoverSchurPinRotatedSource u z w v)/n))))) ≤
      ENNReal.ofReal (Real.pi/θ) * ENNReal.ofReal ((n⁻¹ * ∑ i, crossoverSchurPinMixedPrecision (F i) (S i) u)⁻¹) := by
  intro S n
  let B (i : J) := u.val*F i*u.valᴴ
  let D := frameMassThreePointAverage (finRotate (l+1)) B
  let m i := crossoverSchurPinMixedPrecision (F i) (S i) u
  have hB (i : J) : (B i).PosDef := (show IsUnit u.val from Unitary.isUnit_coe).posDef_star_right_conjugate_iff.mpr (hF i)
  have hD i : (D i).PosDef := frameMassThreePointAverage_posDef _ B hB i
  have hDS i : D i = u.val*S i*u.valᴴ := by
    simp only [D,S,B,frameMassThreePointAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_add]
  have hn : 0<n := by dsimp [n]; positivity
  obtain ⟨P,a,b,hP,hForm⟩ := exists_ginibreSchurMassCost_rankTwo_gaussian B hB
  have h0 : (!![0,0;0,0]:M)=0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hprec := (hForm 0 0).1 (1:ℂ)
  dsimp only at hprec
  rw [mul_zero,mul_zero,sub_zero,neg_zero,h0,add_zero,Complex.normSq_one,mul_one,
    show ginibreSchurMassCost B 0 = 0 by simp [ginibreSchurMassCost],zero_add] at hprec
  have hPm : P = ∑ i, m i := by
    rw [← hprec,ginibreSchurMassCost_rankTwo B hB]
    apply Finset.sum_congr rfl
    intro i _
    change crossoverRankTwoSiteSchurCost (B i) (D i) 0 0 1 = _
    simp only [crossoverRankTwoSiteSchurCost,map_zero,mul_zero,zero_add,add_zero,sub_zero,map_one,mul_one,
      hDS,det_unitary_congruence]
    rfl
  let E (v : ℂ) := ginibreSchurMassCost F (crossoverSchurPinRotatedSource u z w v)/n
  let d := a*w-b*z
  have hE v : E v = ginibreSchurMassCost B !![z,v;0,w]/n := by
    unfold E crossoverSchurPinRotatedSource
    rw [ginibreSchurMassCost_unitary]
  have hbase : 0 ≤ E (-d) := by
    rw [hE,ginibreSchurMassCost_rankTwo B hB]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ finite_site_nonneg (hB i) (hD i) z w _) hn.le
  have hsq v : E v = E (-d)+(P/n)*Complex.normSq (v+d) := by
    rw [hE,hE]
    have hv := (hForm z w).1 v
    change ginibreSchurMassCost B !![z,v;0,w] = ginibreSchurMassCost B !![z,-d;0,w]+P*_ at hv
    rw [hv]
    ring
  have hs v : θ*E v = θ*E (-d)+(θ*(P/n))*Complex.normSq (v+d) := by
    nth_rw 1 [hsq v]
    ring
  have hpos := mul_pos hθ (div_pos hP hn)
  have hi := (crossoverSchurPinHasSquare.regular (E:=fun v ↦ θ*E v) ⟨_,hpos,_,d,hs⟩).2
  change (∫⁻ v, ENNReal.ofReal (Real.exp (-(θ*E v)))) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    integral_exp_neg_schurPin_of_square hpos _ _ _ hs,← ENNReal.ofReal_mul (div_pos Real.pi_pos hθ).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 1*(Real.pi/(θ*(P/n))) := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le hbase))) (div_nonneg Real.pi_pos.le hpos.le)
    _ = _ := by rw [hPm]; change 1*(Real.pi/(θ*((∑ i,m i)/n))) = Real.pi/θ*(n⁻¹*(∑ i,m i))⁻¹; ring

theorem lintegral_pin_crossoverSchurMassCost_rotated_le (F : J → M) (hF : ∀ i, (F i).PosDef)
    (u : U) (z w : ℂ) :
    let S := frameMassThreePointAverage (finRotate (l+1)) F
    let n := ((l+1:ℕ):ℝ)
    (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-(ginibreSchurMassCost F (crossoverSchurPinRotatedSource u z w v)/n)))) ≤
      ENNReal.ofReal Real.pi * ENNReal.ofReal ((n⁻¹ * ∑ i, crossoverSchurPinMixedPrecision (F i) (S i) u)⁻¹) := by
  simpa only [one_mul,div_one] using lintegral_pin_crossoverSchurMassCost_rotated_scaled_le F hF u z w (θ:=1) zero_lt_one

theorem lintegral_haar_pin_crossoverSchurMassCost_finite_scaled (F : J → M) (hF : ∀ i, (F i).PosDef) (z w : ℂ) {θ : ℝ} (hθ : 0 < θ) :
    let S := frameMassThreePointAverage (finRotate (l+1)) F
    let n := ((l+1:ℕ):ℝ)
    (∫⁻ u : U, (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-(θ*(ginibreSchurMassCost F
      (crossoverSchurPinRotatedSource u z w v)/n))))) ∂complexUnitaryHaar I) ≤
      ENNReal.ofReal ((Real.pi/θ) * Real.exp (frameMassAction F S/(2*n))) := by
  intro S n
  have h := lintegral_inv_mean_crossoverSchurPinMixedPrecision F S hF (frameMassThreePointAverage_posDef _ F hF)
  simp only [Fintype.card_fin] at h
  refine (lintegral_mono (fun u ↦ lintegral_pin_crossoverSchurMassCost_rotated_scaled_le F hF u z w hθ)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (div_pos Real.pi_pos hθ).le]
  exact mul_le_mul' le_rfl h

theorem lintegral_haar_pin_crossoverSchurMassCost_finite (F : J → M) (hF : ∀ i, (F i).PosDef) (z w : ℂ) :
    let S := frameMassThreePointAverage (finRotate (l+1)) F
    let n := ((l+1:ℕ):ℝ)
    (∫⁻ u : U, (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-(ginibreSchurMassCost F
      (crossoverSchurPinRotatedSource u z w v)/n)))) ∂complexUnitaryHaar I) ≤
      ENNReal.ofReal (Real.pi * Real.exp (frameMassAction F S/(2*n))) := by
  simpa only [one_mul,div_one] using lintegral_haar_pin_crossoverSchurMassCost_finite_scaled F hF z w (θ:=1) zero_lt_one

end NHBandPoisson
