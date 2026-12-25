module

public import NHBandPoisson.CrossoverArcBridgeWordPowerMoment
public import NHBandPoisson.CrossoverArcBridgePhaseProduct

/-! An alternating pair product has the Gaussian increment moment
multiplied by its deterministic spatial marks. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcPairedBridgeProduct {I : Type*} [Fintype I]
    (a b : I→unitInterval) (h : unitInterval→ℂ) (m : ℤ) (f : P×P) : ℂ :=
  ∏ i, (h (a i)*Complex.exp (-crossoverArcBridgePhase m f (a i))*
    Complex.exp (crossoverArcBridgePhase m f (b i)))

theorem continuous_crossoverArcBridgePhase_path (m : ℤ) (u : unitInterval) :
    Continuous (fun f : P×P ↦ crossoverArcBridgePhase m f u) := by
  have hF : Continuous (fun f : P×P ↦ (f.1 u:ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_eval_const u).comp continuous_fst)
  have hG : Continuous (fun f : P×P ↦ (f.2 u:ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_eval_const u).comp continuous_snd)
  exact (hF.neg.add (continuous_const.mul hG)).add continuous_const

theorem continuous_crossoverArcPairedBridgeProduct {I : Type*} [Fintype I]
    (a b : I→unitInterval) (h : unitInterval→ℂ) (m : ℤ) :
    Continuous (crossoverArcPairedBridgeProduct a b h m) := by
  unfold crossoverArcPairedBridgeProduct
  exact continuous_finsetProd _ fun i _ ↦
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_crossoverArcBridgePhase_path m (a i)).neg)).mul
      (Complex.continuous_exp.comp (continuous_crossoverArcBridgePhase_path m (b i)))

theorem crossoverArcPairedBridgeProduct_eq {I : Type*} [Fintype I]
    (a b : I→unitInterval) (h : unitInterval→ℂ) (m : ℤ) (f : P×P) :
    crossoverArcPairedBridgeProduct a b h m f=(∏ i,h (a i))*
      Complex.exp (-(crossoverArcBridgeIncrementSum a b f.1:ℂ)+
        Complex.I*(crossoverArcBridgeIncrementSum a b f.2:ℂ)+
        2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*((∑ i,((b i:ℝ)-a i):ℝ):ℂ)) := by
  rw [← sum_crossoverArcBridgePhase_sub m f a b,Complex.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_eq_add_neg,Complex.exp_add]
  ring

theorem integrable_and_integral_crossoverArcPairedBridgeProduct_norm_pow_le
    {I : Type*} [Fintype I] {T : ℝ} (hT : 0≤T) (a b : I→unitInterval)
    (h : unitInterval→ℂ) (hh : ∀ x,‖h x‖≤1) (m : ℤ) (k : ℕ)
    (hVar : variance (crossoverArcBridgeIncrementSum a b)
      (crossoverBrownianBridgePathLaw T)≤T/4) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let F (f : P×P) := ‖crossoverArcPairedBridgeProduct a b h m f‖^k
    Integrable F (μ.prod μ) ∧ (∫ f,F f ∂μ.prod μ)≤Real.exp (T/8*(k:ℝ)^2) := by
  intro μ F
  let D := ∏ i,h (a i)
  let S := crossoverArcBridgeIncrementSum a b
  let z := 2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*((∑ i,((b i:ℝ)-a i):ℝ):ℂ)
  let G (f : P×P) := ‖Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z)‖^k
  have hZ : z.re=0 := by
    dsimp only [z]
    simp [Complex.mul_re,Complex.mul_im]
  have hEq (f : P×P) : F f=‖D‖^k*G f := by
    change ‖crossoverArcPairedBridgeProduct a b h m f‖^k=_
    rw [crossoverArcPairedBridgeProduct_eq a b h m f,norm_mul,mul_pow]
  have hD : ‖D‖^k≤1 := by
    rw [← one_pow k]
    apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp only [D]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hh (a i))
  have hMoment : Integrable G (μ.prod μ) ∧
      (∫ f,G f ∂μ.prod μ)=Real.exp (variance S μ/2*(k:ℝ)^2+(k:ℝ)*z.re) :=
    integrable_and_integral_crossoverArcBridgeWord_norm_pow hT a b z k
  rw [funext hEq]
  refine ⟨hMoment.1.const_mul _,?_⟩
  rw [integral_const_mul,hMoment.2,hZ,mul_zero,add_zero]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hD).trans ?_
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right hVar (by norm_num : 0≤(2:ℝ))).trans_eq (by ring))
    (sq_nonneg _)

end NHBandPoisson
