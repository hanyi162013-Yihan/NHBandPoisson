module

public import NHBandPoisson.GinibreGammaConcentration
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! The radial majorant appearing in the absolute defect estimate is
a translated, truncated gamma density with an explicit multiplier. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

def crossoverRadialGammaConstant (n : ℕ) (W q : ℝ) : ℝ :=
  (n.factorial:ℝ)/W^n*Real.exp (W*q)

theorem crossoverRadialGamma_density (n : ℕ) {W q R : ℝ} (hW : 0<W) (hq : 0≤q) (hR : 0≤R) :
    W*Real.exp (-W*R)*(q+R)^n =
      crossoverRadialGammaConstant n W q*gammaPDFReal ((n:ℝ)+1) W (q+R) := by
  have hqR : 0≤q+R := add_nonneg hq hR
  unfold gammaPDFReal crossoverRadialGammaConstant
  rw [ite_eq_left hqR,Real.Gamma_nat_eq_factorial,add_sub_cancel_right,Real.rpow_natCast,
    Real.rpow_add hW,Real.rpow_natCast,Real.rpow_one]
  have he : Real.exp (W*q)*Real.exp (-(W*(q+R)))=Real.exp (-W*R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (W*(q+R)^n)*(Real.exp (W*q)*Real.exp (-(W*(q+R)))) := by rw [he]; ring
    _ = _ := by
      have hf : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp

theorem lintegral_crossoverRadialGamma (n : ℕ) {W q : ℝ} (hW : 0<W) (hq : 0≤q)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ R in Ici (0:ℝ), ENNReal.ofReal (W*Real.exp (-W*R)*(q+R)^n)*F R) =
      ENNReal.ofReal (crossoverRadialGammaConstant n W q)*
        (∫⁻ y in Ici q, F (y-q) ∂gammaMeasure ((n:ℝ)+1) W) := by
  let B := ENNReal.ofReal (crossoverRadialGammaConstant n W q)
  let a : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft q
  have ha : MeasurePreserving a (volume : Measure ℝ) volume := measurePreserving_add_left volume q
  let g (y : ℝ) := gammaPDF ((n:ℝ)+1) W y*F (y-q)
  have he : a '' Ici (0:ℝ)=Ici q := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change q≤q+x
      exact le_add_of_nonneg_right hx
    · intro hy
      exact ⟨y-q,sub_nonneg.mpr hy,by change q+(y-q)=y; ring⟩
  have hChange := ha.setLIntegral_comp_emb a.measurableEmbedding g (Ici (0:ℝ))
  rw [he] at hChange
  calc
    _ = ∫⁻ R in Ici (0:ℝ), B*g (a R) := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro R hR
      dsimp only
      rw [crossoverRadialGamma_density n hW hq hR,ENNReal.ofReal_mul (by unfold crossoverRadialGammaConstant; positivity)]
      change B*gammaPDF ((n:ℝ)+1) W (q+R)*F R=B*(gammaPDF ((n:ℝ)+1) W (q+R)*F (q+R-q))
      rw [add_comm q R,add_sub_cancel_right,mul_assoc]
    _ = B*(∫⁻ y in Ici q, g y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hChange]
    _ = _ := by
      have hPDF : Measurable (gammaPDF ((n:ℝ)+1) W) := (measurable_gammaPDFReal _ _).ennreal_ofReal
      have hShift : Measurable (fun y : ℝ ↦ F (y-q)) := hF.comp (measurable_id.sub_const q)
      unfold gammaMeasure
      rw [restrict_withDensity measurableSet_Ici,lintegral_withDensity_eq_lintegral_mul _ hPDF hShift]
      rfl


theorem lintegral_crossoverUnitMeanGamma_polynomial_le {W q : ℝ} (hW : 0<W) (hq : 0≤q)
    (j : ℕ) (hJ : 2*(j:ℝ)≤W) :
    (∫⁻ y in Ici q, ENNReal.ofReal ((1+y-q)^j) ∂gammaMeasure W W)≤
      ENNReal.ofReal (Real.exp (2*j)) := by
  let μ := gammaMeasure W W
  have hJ₀ : 0≤(j:ℝ) := Nat.cast_nonneg _
  have hRate : 0<W-(j:ℝ) := by linarith only [hJ,hW,hJ₀]
  let f (y : ℝ) := ENNReal.ofReal (Real.exp ((j:ℝ)*y))
  have hMono : (∫⁻ y in Ici q, ENNReal.ofReal ((1+y-q)^j) ∂μ)≤∫⁻ y, f y ∂μ := by
    rw [← lintegral_indicator measurableSet_Ici]
    apply lintegral_mono
    intro y
    by_cases hy : y∈Ici q
    · rw [indicator_of_mem hy]
      have hy₀ : 0≤y := hq.trans hy
      have hp : (1+y-q)^j≤(Real.exp y)^j :=
        pow_le_pow_left₀ (by linarith only [show q≤y from hy])
          (by linarith only [Real.add_one_le_exp y,hq]) _
      rw [← Real.exp_nat_mul] at hp
      exact ENNReal.ofReal_le_ofReal hp
    · rw [indicator_of_notMem hy]
      exact zero_le
  have hInt := lintegral_exp_neg_mul_realShapeGamma (a:=W) (r:=W) (u:=-(j:ℝ)) hW hW (by linarith only [hRate])
  simp only [neg_neg,← sub_eq_add_neg] at hInt
  refine hMono.trans ?_
  change (∫⁻ y, ENNReal.ofReal (Real.exp ((j:ℝ)*y)) ∂μ)≤_
  rw [hInt]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (div_pos hW hRate)]
  apply Real.exp_le_exp.mpr
  have hLog := Real.log_le_sub_one_of_pos (div_pos hW hRate)
  have hStep : W*(W/(W-(j:ℝ))-1)≤2*j := by
    rw [div_sub_one (ne_of_gt hRate),← mul_div_assoc]
    exact (div_le_iff₀ hRate).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hJ hJ₀])
  exact ((mul_le_mul_of_nonneg_left hLog hW.le).trans hStep).trans_eq' (mul_comm W _)

theorem crossoverUnitMeanGamma_lowerTail {W ε : ℝ} (hW : 0<W) (hε : 0<ε) (hε' : ε<1) :
    gammaMeasure W W (Iic (1-ε))≤ENNReal.ofReal (Real.exp (-W*(-ε-Real.log (1-ε)))) := by
  let μ := gammaMeasure W W
  let u := W*ε/(1-ε)
  have hu : 0<u := by unfold u; positivity
  let d := ENNReal.ofReal (Real.exp (u*(1-ε)))
  let f (y : ℝ) := ENNReal.ofReal (Real.exp (-u*y))
  have hBound : μ (Iic (1-ε))≤d*∫⁻ y, f y ∂μ := by
    rw [← lintegral_indicator_one measurableSet_Iic,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    by_cases hx : x∈Iic (1-ε)
    · rw [indicator_of_mem hx,Pi.one_apply]
      change 1≤ENNReal.ofReal (Real.exp (u*(1-ε)))*ENNReal.ofReal (Real.exp (-u*x))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
        show (1:ℝ≥0∞)=ENNReal.ofReal (Real.exp 0) by simp]
      have hX := mul_le_mul_of_nonneg_left (show x≤1-ε from hx) hu.le
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hX]))
    · rw [indicator_of_notMem hx]
      exact zero_le
  refine hBound.trans_eq ?_
  unfold f
  rw [lintegral_exp_neg_mul_realShapeGamma hW hW (add_pos hW hu),← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hFrac : W/(W+u)=1-ε := by
    unfold u
    field_simp
    ring
  rw [hFrac,Real.rpow_def_of_pos (sub_pos.mpr hε'),← Real.exp_add]
  congr 2
  unfold u
  field_simp
  ring

end NHBandPoisson
