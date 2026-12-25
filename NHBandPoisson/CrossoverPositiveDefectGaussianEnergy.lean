module

public import NHBandPoisson.CrossoverPositiveDefectRetainedField
public import NHBandPoisson.GinibreFrameEnergyMoments
public import NHBandPoisson.CrossoverGaussianWeightedVolume

/-! The completed Gaussian has the quadratic energy moment needed for
the retained frame, uniformly in the deleted-site set. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_crossoverGaussian_exp_coordinateEnergy_le
    {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {a t W : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hW : 0 < W)
    (hT : 2*t ≤ a*W)
    (hLower : ∀ x, a*(∑ i, (x i)^2) ≤ x ⬝ᵥ A *ᵥ x) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) ((2*W)⁻¹ • A⁻¹)
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*∑ i, (x i)^2)) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((Fintype.card I:ℝ)*(t/a)/W)) := by
  intro μ
  let f (w : ℝ) (x : I → ℝ) := ENNReal.ofReal (Real.exp (-w*(x ⬝ᵥ A *ᵥ x)))
  let G (x : EuclideanSpace ℝ I) := ENNReal.ofReal (Real.exp (t*∑ i, (x i)^2))
  let Z := ∫⁻ x, f W x
  let b := t/a
  have hb : 0 ≤ b := div_nonneg ht ha.le
  have hb₂ : b/W ≤ 1/2 := by
    apply (div_le_iff₀ hW).mpr
    apply (div_le_iff₀ ha).mpr
    change t ≤ 1/2*W*a
    linarith only [hT,show (1/2:ℝ)*W*a=a*W/2 by ring]
  have hg : Measurable G := (Real.measurable_exp.comp ((Finset.measurable_fun_sum _
    (fun i _ => ((PiLp.continuous_apply 2 (fun _ : I => ℝ) i).measurable.pow_const 2))).const_mul t)).ennreal_ofReal
  have hZ : Z = ENNReal.ofReal ((Real.sqrt A.det)⁻¹*(Real.sqrt (Real.pi/W))^Fintype.card I) := by
    have h := lintegral_exp_neg_gaussianQuadratic hA (W:=2*W) (by positivity)
    rw [show 2*Real.pi/(2*W)=Real.pi/W by ring] at h
    rw [← h]
    apply lintegral_congr
    intro x
    unfold f
    congr 2
    ring
  have hPos : Z ≠ 0 := by
    rw [hZ]
    exact (ENNReal.ofReal_pos.mpr (by positivity [hA.det_pos])).ne'
  have hFin : Z ≠ ⊤ := hZ.trans_ne ENNReal.ofReal_ne_top
  have hDom (x : I → ℝ) : G (toLp 2 x)*f W x ≤ f ((1-b/W)*W) x := by
    unfold G f
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hLower x) hb
    have he : b*a = t := div_mul_cancel₀ _ ha.ne'
    rw [← mul_assoc,he] at h
    change t*(∑ i, (x i)^2)+ -W*(x ⬝ᵥ A *ᵥ x) ≤
      -((1-b/W)*W)*(x ⬝ᵥ A *ᵥ x)
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hW.ne']
    linarith only [h]
  have hc := lintegral_crossoverGaussianQuadratic_weighted hA hW G hg
  have hr := lintegral_crossoverGaussianQuadratic_rescale_le hA hW (div_nonneg hb hW.le) hb₂
  change (∫⁻ x, f ((1-b/W)*W) x) ≤
    ENNReal.ofReal (Real.exp ((Fintype.card I:ℝ)*(b/W))) * Z at hr
  have h := hc.ge.trans ((lintegral_mono hDom).trans hr)
  change (∫⁻ x, G x ∂μ)*Z ≤ _ at h
  have h' := mul_le_mul' h (le_rfl : Z⁻¹ ≤ Z⁻¹)
  simpa only [mul_assoc,ENNReal.mul_inv_cancel hPos hFin,mul_one,mul_div_assoc] using h'

theorem ginibreFrameFieldEnergy_retainedSiteProjection_le {k n : ℕ}
    (D : Finset (Fin (n+1))) (x : EuclideanSpace ℝ (Fin (n+1) × GinibreHermitianComponent (k+1))) :
    ginibreFrameFieldEnergy (crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection D x)) ≤
      ∑ p, (x p)^2 := by
  unfold ginibreFrameFieldEnergy crossoverOpenFrameGaussianField
  simp_rw [ginibreHermitianFrobeniusSq_eq_component,ginibreHermitianTangentComponent_ofComponents,
    crossoverRetainedSiteProjection_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => by
    by_cases hi : i ∈ D
    · simp only [ite_eq_left hi,zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · rw [ite_eq_right hi]

end NHBandPoisson
