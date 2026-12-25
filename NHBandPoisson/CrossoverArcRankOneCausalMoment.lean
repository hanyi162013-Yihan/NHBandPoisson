module

public import NHBandPoisson.CrossoverArcShortArcResponseAverage

/-! The gauged rank-one continuum moment agrees with the short-arc
series at every source, including zero. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcRankOneCausalSecondMoment (T : ℝ≥0) (d : ℝ) (w : ℂ) : ℂ :=
  let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
  let r := (Real.sqrt (T:ℝ):ℂ)*w
  let s := (Real.sqrt (T:ℝ):ℂ)*conj w
  Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
    (∑' m : ℤ,∫ f,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
      crossoverArcBridgeResponse r s d m f) ∂μ)

theorem crossoverArcRankOneCausalSecondMoment_eq_shortArcSeries {T : ℝ≥0} (hT : 0<T)
    {d : ℝ} (hd : 0≤d) (hd₁ : d≤1) (w : ℂ) :
    crossoverArcRankOneCausalSecondMoment T d w=
      (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue T⁻¹) T d (‖w‖^2):ℂ) := by
  let r := (Real.sqrt (T:ℝ):ℂ)*w
  let s := (Real.sqrt (T:ℝ):ℂ)*conj w
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have hCouple : r*s=((T:ℝ)*‖w‖^2:ℝ) := by
    calc
      _ = (Real.sqrt (T:ℝ):ℂ)^2*(w*conj w) := by dsimp only [r,s]; ring
      _ = _ := by
        rw [Complex.mul_conj',← Complex.ofReal_pow,Real.sq_sqrt hT'.le,Complex.ofReal_mul,
          Complex.ofReal_pow]
  have hNZ : r*s≠0 ∨ (r=0 ∧ s=0) := by
    by_cases hw : w=0
    · exact Or.inr (by simp [r,s,hw])
    · apply Or.inl
      rw [hCouple]
      exact_mod_cast (mul_ne_zero hT'.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hw)))
  let μ : Measure (P×P) := (crossoverBrownianBridgePathLaw T : Measure P).prod
    (crossoverBrownianBridgePathLaw T : Measure P)
  change Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
    (∑' m : ℤ,∫ f,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
      crossoverArcBridgeResponse r s d m f) ∂μ)=_
  rw [crossoverArcBridgeResponse_average_eq_shortArcSeries hT hd hd₁ r s hNZ,hCouple]
  unfold crossoverArcShortArcSecondMoment
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_tsum,Complex.ofReal_pow]

theorem norm_crossoverArcRankOneCausalSecondMoment_le {T : ℝ≥0} (hT : 0<T)
    {d : ℝ} (hd : 0<d) (hd₁ : d≤1) (w : ℂ) :
    ‖crossoverArcRankOneCausalSecondMoment T d w‖≤
      d*Real.exp ((d+(T:ℝ)*d^2/6)*‖w‖^2) := by
  have ht : 0<T⁻¹ := inv_pos.mpr hT
  obtain ⟨hPos,hBound⟩ := crossoverArcShortArcSecondMoment_bounds
    (continuous_crossoverArcCircleHeatValue ht) (crossoverArcCircleHeatValue_nonneg _)
    (crossoverArcCircleHeatValue_periodic _) (integral_crossoverArcCircleHeatValue ht)
    hd hd₁ T.coe_nonneg (sq_nonneg ‖w‖)
  rw [crossoverArcRankOneCausalSecondMoment_eq_shortArcSeries hT hd.le hd₁,Complex.norm_real,
    Real.norm_of_nonneg hPos.le]
  exact hBound

end NHBandPoisson
