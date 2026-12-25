module

public import NHBandPoisson.CrossoverBrownianExcursionTail
public import NHBandPoisson.CrossoverCholeskyDiagonalBridgeProjection
public import NHBandPoisson.CrossoverCholeskyDiagonalExpMoment

/-! The running maximum of a bridge increment over a short interval
has the same Gaussian tail scale as an ordinary Brownian increment. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem map_crossoverBrownianFreeDriverLaw_bridge {T : ℝ} (hT : 0≤T) :
    (crossoverBrownianFreeDriverLaw T : Measure P).map unitIntervalBridge =
      (crossoverBrownianBridgePathLaw T : Measure P) := by
  have h := congrArg (Measure.map Prod.fst) (map_crossoverBrownianFreeDriverLaw_bridge_endpoint hT)
  simpa only [Measure.map_map measurable_fst
    (continuous_unitIntervalBridge.measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable),
    Function.comp_def,Measure.map_fst_prod,measure_univ,one_smul] using h

theorem norm_crossoverRebasedIntervalPath_bridge_le
    (a b : unitInterval) (hab : a≤b) (f : P) :
    let L : P→L[ℝ]P := crossoverRebasedIntervalPath a (crossoverAffineTime a b hab)
    ‖L (unitIntervalBridge f)‖ ≤ ‖L f‖ + ((b:ℝ)-(a:ℝ))*‖f‖ := by
  intro L
  let d := (b:ℝ)-(a:ℝ)
  have hL : L (unitIntervalBridge f) = L f - (f 1*d) • unitIntervalTime := by
    ext t
    change unitIntervalBridge f (crossoverAffineTime a b hab t)-unitIntervalBridge f a =
      f (crossoverAffineTime a b hab t)-f a-(f 1*d)*(t:ℝ)
    rw [unitIntervalBridge_apply,unitIntervalBridge_apply]
    change f (crossoverAffineTime a b hab t)-(d*(t:ℝ)+(a:ℝ))*f 1 -
      (f a-(a:ℝ)*f 1)=_
    ring
  rw [hL]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul,norm_unitIntervalTime,mul_one,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f 1) (sub_nonneg.mpr hab)

theorem exists_measureReal_crossoverBrownianBridge_interval_norm_ge_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ}, 0<T →
      ∀ (a b : unitInterval) (hab : a<b) {r : ℝ}, 0≤r →
        (crossoverBrownianBridgePathLaw T : Measure P).real
          {f | r≤‖crossoverRebasedIntervalPath a (crossoverAffineTime a b hab.le) f‖} ≤
        C*Real.exp (-c*r^2/(T*((b:ℝ)-(a:ℝ)))) := by
  obtain ⟨c₁,C₁,hc₁,hC₁,hInt⟩ := exists_measureReal_crossoverBrownianFreeDriver_interval_norm_ge_le
  obtain ⟨c₂,C₂,hc₂,hC₂,hNorm⟩ := exists_measureReal_crossoverBrownianFreeDriver_norm_ge_le
  let c := min c₁ c₂ / 4
  have hc : 0<c := div_pos (lt_min hc₁ hc₂) (by norm_num)
  refine ⟨c,C₁+C₂,hc,add_nonneg hC₁ hC₂,?_⟩
  intro T hT a b hab r hr
  let d := (b:ℝ)-(a:ℝ)
  have hd : 0<d := sub_pos.mpr hab
  have hd₁ : d≤1 := sub_le_iff_le_add.mpr (b.2.2.trans (le_add_of_nonneg_right a.2.1))
  let L : P→L[ℝ]P := crossoverRebasedIntervalPath a (crossoverAffineTime a b hab.le)
  let μ : Measure P := crossoverBrownianFreeDriverLaw T
  let E : Set P := {f | r≤‖L f‖}
  let F : Set P := {f | r/2≤‖L f‖}
  let G : Set P := {f | r/(2*d)≤‖f‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const L.continuous.norm.measurable
  have hSub : unitIntervalBridge ⁻¹' E ⊆ F∪G := by
    intro f hf
    change r≤‖L (unitIntervalBridge f)‖ at hf
    by_contra hn
    have hF : ‖L f‖<r/2 := lt_of_not_ge (fun h ↦ hn (Or.inl h))
    have hG : ‖f‖<r/(2*d) := lt_of_not_ge (fun h ↦ hn (Or.inr h))
    have hG' : d*‖f‖<r/2 := by
      have h := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hd)).mp hG
      linarith
    have h := hf.trans (norm_crossoverRebasedIntervalPath_bridge_le a b hab.le f)
    linarith
  have hF := hInt hT a b hab (div_nonneg hr (by norm_num : (0:ℝ)≤2))
  have hG := hNorm hT (div_nonneg hr (mul_nonneg (by norm_num : (0:ℝ)≤2) hd.le))
  change μ.real F ≤ C₁*Real.exp (-c₁*(r/2)^2/(T*d)) at hF
  change μ.real G ≤ C₂*Real.exp (-c₂*(r/(2*d))^2/T) at hG
  have hFexp : -c₁*(r/2)^2/(T*d) ≤ -c*r^2/(T*d) := by
    apply div_le_div_of_nonneg_right _ (mul_nonneg hT.le hd.le)
    have h := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg r)
    dsimp [c]
    nlinarith
  have hGexp : -c₂*(r/(2*d))^2/T ≤ -c*r^2/(T*d) := by
    rw [div_pow,div_le_div_iff₀ hT (mul_pos hT hd),← mul_div_assoc,div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos (by norm_num) hd))).2
    have hMin : c*4*d≤c₂ := by
      have h := mul_le_mul_of_nonneg_left hd₁ (le_min hc₁.le hc₂.le)
      dsimp [c]
      nlinarith [min_le_right c₁ c₂]
    have h := mul_le_mul_of_nonneg_right hMin (mul_nonneg (sq_nonneg r) (mul_nonneg hT.le hd.le))
    nlinarith
  change (crossoverBrownianBridgePathLaw T : Measure P).real E ≤ _
  rw [← map_crossoverBrownianFreeDriverLaw_bridge hT.le,measureReal_def,
    Measure.map_apply continuous_unitIntervalBridge.measurable hE,← measureReal_def]
  calc
    _ ≤ μ.real F + μ.real G := (measureReal_mono hSub).trans (measureReal_union_le _ _)
    _ ≤ C₁*Real.exp (-c*r^2/(T*d)) + C₂*Real.exp (-c*r^2/(T*d)) :=
      add_le_add (hF.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hFexp) hC₁))
        (hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hGexp) hC₂))
    _ = _ := (add_mul _ _ _).symm

end NHBandPoisson
