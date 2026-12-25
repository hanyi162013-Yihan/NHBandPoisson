module

public import NHBandPoisson.GaussianHolomorphicMixture
public import NHBandPoisson.RingFiberTranslation

/-! Translate the center of the local density bound while keeping the
same Gaussian quadratic cost. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem gaussianHolomorphicWeight_translate (a : ℝ) (f : ℂ → ℂ) (z t : ℂ) :
    gaussianHolomorphicWeight a f (z+t)=Real.exp (-a*‖z‖^2)*
      gaussianHolomorphicWeight a (fun w ↦ Complex.exp (-(a:ℂ)*conj z*w)*f (z+w)) t := by
  unfold gaussianHolomorphicWeight
  rw [exp_gaussian_cost_translate a z t,norm_mul,mul_pow]
  ring

set_option maxHeartbeats 750000 in
theorem gaussianHolomorphicMixture_variation_at
    (μ : Measure Ω) [SFinite μ] (b : Ω → ℝ≥0∞) (a : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hb : Measurable b) (ha : Measurable a) (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2))
    (hEntire : ∀ p, Differentiable ℂ (f p)) (hA : ∀ p, 0≤a p) (z : ℂ) {R : ℝ} (hR : 0<R)
    (hScale : ∀ p, a p*R^2≤24) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D := gaussianHolomorphicMixture μ b a f
    let M := ∫⁻ w in ball z R, D w
    let C := gaussianHolomorphicDiskScale R
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*M
    D z≤ENNReal.ofReal C*M ∧ D (z+ζ)≤D z+E ∧ D z≤D (z+ζ)+E := by
  let b' (p : Ω) := b p*ENNReal.ofReal (Real.exp (-a p*‖z‖^2))
  let f' (p : Ω) (t : ℂ) := Complex.exp (-(a p:ℂ)*conj z*t)*f p (z+t)
  let D := gaussianHolomorphicMixture μ b a f
  let D' := gaussianHolomorphicMixture μ b' a f'
  have hb' : Measurable b' := hb.mul (ENNReal.measurable_ofReal.comp (ha.neg.mul_const _).exp)
  have hf' : Measurable (fun p : Ω × ℂ ↦ f' p.1 p.2) := by
    have hca : Measurable (fun p : Ω × ℂ ↦ (a p.1:ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (ha.comp measurable_fst)
    have hTranslate : Measurable (fun p : Ω × ℂ ↦ (p.1,z+p.2)) :=
      measurable_fst.prodMk (measurable_snd.const_add z)
    exact (Complex.continuous_exp.measurable.comp ((hca.neg.mul_const _).mul measurable_snd)).mul
      (hf.comp hTranslate)
  have hE' (p : Ω) : Differentiable ℂ (f' p) := by
    have hLinear : Differentiable ℂ (fun t : ℂ ↦ -(a p:ℂ)*conj z*t) := differentiable_id.const_mul _
    have hShift : Differentiable ℂ (fun t : ℂ ↦ z+t) := differentiable_id.const_add _
    exact (Complex.differentiable_exp.comp hLinear).mul ((hEntire p).comp hShift)
  have hEq (t : ℂ) : D' t=D (z+t) := by
    unfold D' D gaussianHolomorphicMixture
    apply lintegral_congr
    intro p
    rw [gaussianHolomorphicWeight_translate (a p) (f p)]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    unfold b' f'
    ac_rfl
  have hZ : D' 0=D z := by rw [hEq,add_zero]
  have hM : (∫⁻ t in ball (0:ℂ) R, D' t)=(∫⁻ w in ball z R, D w) := by
    have hMP : MeasurePreserving (fun t : ℂ ↦ z+t) volume volume :=
      measurePreserving_add_left volume z
    have hBall : (fun t : ℂ ↦ z+t) ⁻¹' ball z R=ball (0:ℂ) R := by
      ext t
      change dist (z+t) z<R ↔ dist t 0<R
      have hDist : dist (z+t) z=dist t 0 := by
        rw [dist_eq_norm,dist_zero_right,show z+t-z=t by abel]
      rw [hDist]
    simp_rw [hEq]
    exact hBall ▸ hMP.setLIntegral_comp_preimage measurableSet_ball (measurable_gaussianHolomorphicMixture μ hb ha hf)
  have h := gaussianHolomorphicMixture_variation_of_diskIntegral μ b' a f' hb' ha hf' hE' hA hR hScale hζ
  change D' 0≤ENNReal.ofReal (gaussianHolomorphicDiskScale R)*(∫⁻ w in ball (0:ℂ) R, D' w) ∧
    D' ζ≤D' 0+ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R)*(∫⁻ w in ball (0:ℂ) R, D' w) ∧
    D' 0≤D' ζ+ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R)*(∫⁻ w in ball (0:ℂ) R, D' w) at h
  rw [hM,hZ,hEq ζ] at h
  exact h

end NHBandPoisson
