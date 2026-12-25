module

public import NHBandPoisson.CrossoverConeRadialHeatNormalization
public import NHBandPoisson.GinibreWeylGaussianLaw
public import NHBandPoisson.GinibreFiniteProductDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! After scaling the logarithmic eigenvalues by the inverse square root
of time, the analytic identity law is an explicit tilt of the flat Weyl
Gaussian law. The tilt converges to one in L¹. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace NHBandPoisson

local notation "Y[" k "]" => Fin k → ℝ
local notation "ν[" k "]" => Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))
local notation "γ[" k "," v "]" => Measure.pi (fun _ : Fin k ↦ gaussianReal 0 v)

private theorem crossoverConeIdentityRadialHeatDensity_gaussian_factor {k : ℕ} {T : ℝ}
    (hT : 0<T) (y : Y[k]) :
    crossoverConeIdentityRadialHeatDensity T y =
      (∏ i,gaussianPDFReal 0 T.toNNReal (y i))*
        (ginibreWeylGaussianWeight y*crossoverConeWeylRatio y*
          Real.exp (-T*ginibreWeylZeroEnergy k/2)/
          (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k)) := by
  have hM := (ginibreWeylGaussianMass_pos k).ne'
  have hR := (crossoverConeWeylRatio_pos y).ne'
  unfold crossoverConeIdentityRadialHeatDensity crossoverConeContinuousRadialHeatKernel
    crossoverConeGaussianOrbitalFactor crossoverConeRadialHeatFactor ginibreWeylGaussianWeight
  simp only [Pi.zero_apply,zero_div,crossoverConeWeylRatio_zero,one_mul]
  rw [show (fun _ : Fin k ↦ (0:ℝ))=0 from rfl, ginibreOrbitalRealIntegral_zero_right]
  simp only [mul_one,gaussianPDFReal_def,Real.coe_toNNReal _ hT.le,sub_zero,zero_pow
    (by norm_num : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,Finset.prod_const_one]
  rw [crossoverConeWeylDenominator_eq_vandermonde_mul_ratio]
  field_simp [hM,hR,hT.ne']

private theorem crossoverConeIdentityRadialHeatLaw_eq_gaussianTilt {k : ℕ} {T : ℝ} (hT : 0<T) :
    (crossoverConeIdentityRadialHeatLaw (k:=k) hT : Measure Y[k]) =
      (γ[k,T.toNNReal]).withDensity (fun y ↦ ENNReal.ofReal
        (ginibreWeylGaussianWeight y*crossoverConeWeylRatio y*
          Real.exp (-T*ginibreWeylZeroEnergy k/2)/
          (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k))) := by
  let v := T.toNNReal
  let p (y : Y[k]) := ∏ i, gaussianPDF 0 v (y i)
  let w (y : Y[k]) := ginibreWeylGaussianWeight y*crossoverConeWeylRatio y*
    Real.exp (-T*ginibreWeylZeroEnergy k/2)/
      (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k)
  have hv : v≠0 := (Real.toNNReal_pos.mpr hT).ne'
  have hγ : gaussianReal 0 v = (volume:Measure ℝ).withDensity (gaussianPDF 0 v) :=
    gaussianReal_of_var_ne_zero _ hv
  let _ : SigmaFinite ((volume:Measure ℝ).withDensity (gaussianPDF 0 v)) := hγ ▸ inferInstanceAs
    (SigmaFinite (gaussianReal 0 v))
  have hP : γ[k,v] = ν[k].withDensity p := by
    rw [show (fun _ : Fin k ↦ gaussianReal 0 v)=
      (fun _ : Fin k ↦ (volume:Measure ℝ).withDensity (gaussianPDF 0 v)) from funext (fun _ ↦ hγ)]
    exact pi_withDensity_eq_withDensity_fin _ _ (fun _ ↦ measurable_gaussianPDF _ _)
  have hp : Measurable p := Finset.measurable_prod _ fun i _ ↦
    (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
  have hw : Measurable (fun y ↦ ENNReal.ofReal (w y)) :=
    ((((continuous_ginibreWeylGaussianWeight (k:=k)).mul
      (continuous_crossoverConeWeylRatio k)).mul_const _).div_const _).measurable.ennreal_ofReal
  rw [hP,← withDensity_mul _ hp hw]
  change ν[k].withDensity (fun y ↦ ENNReal.ofReal (crossoverConeIdentityRadialHeatDensity T y)) = _
  congr 1
  funext y
  rw [crossoverConeIdentityRadialHeatDensity_gaussian_factor hT]
  change ENNReal.ofReal ((∏ i,gaussianPDFReal 0 v (y i))*w y)=p y*ENNReal.ofReal (w y)
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _))]
  congr 1
  unfold p
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rfl

private theorem map_crossoverCenteredGaussianProduct_scale {k : ℕ} {T : ℝ} (hT : 0<T) :
    (γ[k,1]).map (fun (y : Y[k]) j ↦ Real.sqrt T*y j) = γ[k,T.toNNReal] := by
  let f (y : ℝ) := Real.sqrt T*y
  have hf : Measurable f := measurable_const.mul measurable_id
  change (γ[k,1]).map (fun y j ↦ f (y j))=_
  rw [Measure.pi_map_pi (fun _ : Fin k ↦ hf.aemeasurable)]
  have hVar : NNReal.mk (Real.sqrt T ^ 2) (sq_nonneg _) = T.toNNReal := by
    apply Subtype.ext
    exact (Real.sq_sqrt hT.le).trans (Real.coe_toNNReal T hT.le).symm
  congr 1
  funext i
  unfold f
  rw [gaussianReal_map_const_mul, hVar, mul_zero,mul_one]

private theorem ginibreWeylGaussianWeight_sqrt_smul {k : ℕ} {T : ℝ} (hT : 0<T) (x : Y[k]) :
    ginibreWeylGaussianWeight (fun i ↦ Real.sqrt T*x i)=
      T^crossoverConePositiveRootCount k*ginibreWeylGaussianWeight x := by
  let d := crossoverConePositiveRootCount k
  have hD : (Matrix.vandermonde (fun i ↦ Real.sqrt T*x i)).det =
      (Real.sqrt T)^d*(Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
    simp_rw [← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum]
    rfl
  rw [ginibreWeylGaussianWeight,ginibreWeylGaussianWeight,hD,mul_pow,← pow_mul]
  rw [Nat.mul_comm d 2,pow_mul, Real.sq_sqrt hT.le]

/-- The density change relative to the flat Weyl Gaussian law after scaling by
`T⁻¹/²`. -/
def crossoverConeRadialHeatTangentTilt {k : ℕ} (T : ℝ) (x : Y[k]) : ℝ :=
  Real.exp (-T*ginibreWeylZeroEnergy k/2)*crossoverConeWeylRatio (fun i ↦ Real.sqrt T*x i)

theorem crossoverConeRadialHeatTangentTilt_nonneg {k : ℕ} (T : ℝ) (x : Y[k]) :
    0≤crossoverConeRadialHeatTangentTilt T x :=
  mul_nonneg (Real.exp_nonneg _) (crossoverConeWeylRatio_pos _).le

theorem continuous_crossoverConeRadialHeatTangentTilt (k : ℕ) :
    Continuous (fun p : ℝ×Y[k] ↦ crossoverConeRadialHeatTangentTilt p.1 p.2) := by
  have h₁ : Continuous (fun p : ℝ×Y[k] ↦ Real.exp (-p.1*ginibreWeylZeroEnergy k/2)) := by fun_prop
  have h₂ : Continuous (fun p : ℝ×Y[k] ↦ fun i ↦ Real.sqrt p.1*p.2 i) :=
    continuous_pi fun i ↦ (Real.continuous_sqrt.comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)
  exact h₁.mul ((continuous_crossoverConeWeylRatio k).comp h₂)

@[simp] theorem crossoverConeRadialHeatTangentTilt_zero {k : ℕ} (x : Y[k]) :
    crossoverConeRadialHeatTangentTilt 0 x=1 := by
  have h0 : (fun i ↦ Real.sqrt 0*x i)=0 := by ext i; simp
  unfold crossoverConeRadialHeatTangentTilt
  rw [h0,crossoverConeWeylRatio_zero]
  simp

theorem map_crossoverConeIdentityRadialHeatLaw_tangent {k : ℕ} {T : ℝ} (hT : 0<T) :
    (crossoverConeIdentityRadialHeatLaw (k:=k) hT : Measure Y[k]).map
      (fun y i ↦ (Real.sqrt T)⁻¹*y i) =
      (ginibreWeylGaussianLaw k).withDensity (fun x ↦ ENNReal.ofReal (crossoverConeRadialHeatTangentTilt T x)) := by
  let v := T.toNNReal
  let A (y : Y[k]) (i : Fin k) := Real.sqrt T*y i
  let S (y : Y[k]) (i : Fin k) := (Real.sqrt T)⁻¹*y i
  let g (y : Y[k]) := ENNReal.ofReal (ginibreWeylGaussianWeight y*crossoverConeWeylRatio y*
    Real.exp (-T*ginibreWeylZeroEnergy k/2)/
      (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k))
  let w := ginibreWeylGaussianDensity (k:=k)
  let b (y : Y[k]) := ENNReal.ofReal (crossoverConeRadialHeatTangentTilt T y)
  have hA : Measurable A := measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hS : Measurable S := measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hG : Measurable g := ((((continuous_ginibreWeylGaussianWeight (k:=k)).mul
    (continuous_crossoverConeWeylRatio k)).mul_const _).div_const _).measurable.ennreal_ofReal
  have hw : Measurable w := measurable_ginibreWeylGaussianDensity
  have hb : Measurable b := ((continuous_crossoverConeRadialHeatTangentTilt k).comp
    ((continuous_const : Continuous (fun _ : Y[k] ↦ T)).prodMk continuous_id)).measurable.ennreal_ofReal
  have hm := (ginibreWeylGaussianMass_pos k).ne'
  have hAS (x : Y[k]) : S (A x)=x := by
    ext i
    change (Real.sqrt T)⁻¹*(Real.sqrt T*x i)=x i
    rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hT).ne',one_mul]
  have hB (x : Y[k]) : g (A x)=w x*b x := by
    unfold g w b ginibreWeylGaussianDensity crossoverConeRadialHeatTangentTilt A
    rw [← ENNReal.ofReal_mul (div_nonneg (ginibreWeylGaussianWeight_nonneg _) (ginibreWeylGaussianMass_pos _).le)]
    congr 1
    rw [ginibreWeylGaussianWeight_sqrt_smul hT]
    field_simp [hm,hT.ne']
  rw [crossoverConeIdentityRadialHeatLaw_eq_gaussianTilt hT,ginibreWeylGaussianLaw]
  change ((γ[k,v]).withDensity g).map S = ((γ[k,1]).withDensity w).withDensity b
  rw [← map_crossoverCenteredGaussianProduct_scale hT,← withDensity_mul _ hw hb]
  apply Measure.ext_of_lintegral
  intro f hf
  have hComp : Measurable (f ∘ S) := hf.comp hS
  let F (y : Y[k]) := g y*(f ∘ S) y
  have hF : Measurable F := hG.mul hComp
  rw [lintegral_map hf hS]
  change (∫⁻ y,(f ∘ S) y ∂((γ[k,1]).map A).withDensity g) =
    ∫⁻ y,f y ∂(γ[k,1]).withDensity (w*b)
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hComp,
    lintegral_withDensity_eq_lintegral_mul _ (hw.mul hb) hf]
  change (∫⁻ y,F y ∂(γ[k,1]).map A)=∫⁻ y,(w y*b y)*f y ∂γ[k,1]
  rw [lintegral_map hF hA]
  apply lintegral_congr
  intro x
  change g (A x)*f (S (A x))=(w x*b x)*f x
  rw [hAS,hB]

private theorem continuous_crossoverConeRadialHeatTangentTilt_fixed_time (k : ℕ) (T : ℝ) :
    Continuous (crossoverConeRadialHeatTangentTilt (k:=k) T) :=
  (continuous_crossoverConeRadialHeatTangentTilt k).comp (continuous_const.prodMk continuous_id)

theorem integral_crossoverConeRadialHeatTangentTilt_eq_one (k : ℕ) {T : ℝ} (hT : 0<T) :
    (∫ x,crossoverConeRadialHeatTangentTilt T x ∂ginibreWeylGaussianLaw k)=1 := by
  let μ := ginibreWeylGaussianLaw k
  let e := crossoverConeRadialHeatTangentTilt (k:=k) T
  let p : ProbabilityMeasure Y[k] :=
    (crossoverConeIdentityRadialHeatLaw (k:=k) hT).map (fun y i ↦ (Real.sqrt T)⁻¹*y i)
  have hp : (p : Measure Y[k])=μ.withDensity (ENNReal.ofReal ∘ e) :=
    map_crossoverConeIdentityRadialHeatLaw_tangent hT
  have he : Measurable (ENNReal.ofReal ∘ e) :=
    (continuous_crossoverConeRadialHeatTangentTilt_fixed_time k T).measurable.ennreal_ofReal
  have hTop : ∀ᵐ y ∂μ, ENNReal.ofReal (e y)<⊤ :=
    ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  have h := integral_withDensity_eq_integral_toReal_smul (μ:=μ) (g:=fun _ ↦ (1:ℝ)) he hTop
  rw [← hp] at h
  have hEq (y : Y[k]) : ((ENNReal.ofReal ∘ e) y).toReal • (1:ℝ)=e y := by
    rw [Function.comp_apply,ENNReal.toReal_ofReal (crossoverConeRadialHeatTangentTilt_nonneg T y),
      smul_eq_mul,mul_one]
  rw [show (fun y ↦ ((ENNReal.ofReal ∘ e) y).toReal • (1:ℝ))=e from funext hEq] at h
  exact h.symm.trans (by simp)

theorem tendsto_integral_abs_crossoverConeRadialHeatTangentTilt_sub_one (k : ℕ) :
    Tendsto (fun T : ℝ ↦ ∫ x,|crossoverConeRadialHeatTangentTilt T x-1| ∂ginibreWeylGaussianLaw k)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  let μ := ginibreWeylGaussianLaw k
  let e := crossoverConeRadialHeatTangentTilt (k:=k)
  let q (T : ℝ) (x : Y[k]) := min (e T x) 1
  have hQ (t : ℝ) : Continuous (q t) :=
    (continuous_crossoverConeRadialHeatTangentTilt_fixed_time k t).min continuous_const
  have hQbound (t : ℝ) (x : Y[k]) : ‖q t x‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (crossoverConeRadialHeatTangentTilt_nonneg t x) zero_le_one)]
    exact min_le_right _ _
  have hQint (t : ℝ) : Integrable (q t) μ :=
    (integrable_const (1:ℝ)).mono' (hQ t).aestronglyMeasurable (ae_of_all _ (hQbound t))
  have hQproof : Tendsto (fun t : ℝ ↦ ∫ x,q t x ∂μ) (𝓝[Set.Ioi 0] 0)
      (𝓝 (∫ _ : Y[k],(1:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun t ↦ (hQ t).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ (hQbound t)) (integrable_const _) ?_
    refine ae_of_all _ fun x ↦ ?_
    have hX : Continuous (fun t ↦ q t x) :=
      ((continuous_crossoverConeRadialHeatTangentTilt k).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ ↦ x)))).min continuous_const
    have hz : q 0 x=1 := by simp [q,e]
    rw [← hz]
    exact hX.continuousAt.continuousWithinAt
  have hQlim : Tendsto (fun t : ℝ ↦ ∫ x,q t x ∂μ) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
    simpa only [integral_const,probReal_univ,one_smul] using hQproof
  have hL : Tendsto (fun t : ℝ ↦ 2-2*(∫ x,q t x ∂μ)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have h2 : Tendsto (fun _ : ℝ ↦ (2:ℝ)) (𝓝[Set.Ioi 0] 0) (𝓝 2) := tendsto_const_nhds
    have h := h2.sub (hQlim.const_mul (2:ℝ))
    simpa only [mul_one,sub_self] using h
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with t ht
  have hE : (∫ x,e t x ∂μ)=1 := integral_crossoverConeRadialHeatTangentTilt_eq_one k ht
  have hInt : Integrable (e t) μ := Integrable.of_integral_ne_zero (by rw [hE]; exact one_ne_zero)
  have hDiff (x : Y[k]) : |e t x-1|=e t x+1-2*q t x := by
    change |e t x-1|=e t x+1-2*min (e t x) 1
    by_cases h : e t x≤1
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := (lt_of_not_ge h).le
      rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  show _ = (∫ x,|e t x-1| ∂μ)
  simp_rw [hDiff]
  let F (x : Y[k]) := e t x+1
  let G (x : Y[k]) := 2*q t x
  have hIF : Integrable F μ := hInt.add (integrable_const (1:ℝ))
  have hIG : Integrable G μ := (hQint t).const_mul _
  have hF : (∫ x,F x ∂μ)=2 := by
    have h := integral_add hInt (integrable_const (μ:=μ) (1:ℝ))
    change (∫ x,F x ∂μ)=_ at h
    simpa [hE,one_add_one_eq_two] using h
  have hG : (∫ x,G x ∂μ)=2*(∫ x,q t x ∂μ) := integral_const_mul _ _
  change _ = ∫ x,F x-G x ∂μ
  rw [integral_sub hIF hIG,hF,hG]

theorem tendsto_tvDist_crossoverConeRadialHeatTangentTilt (k : ℕ) :
    Tendsto (fun T : ℝ ↦ tvDist
        ((ginibreWeylGaussianLaw k).withDensity (ENNReal.ofReal ∘ crossoverConeRadialHeatTangentTilt T))
        (ginibreWeylGaussianLaw k))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  refine (tendsto_integral_abs_crossoverConeRadialHeatTangentTilt_sub_one k).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with t ht
  let μ := ginibreWeylGaussianLaw k
  let e := crossoverConeRadialHeatTangentTilt (k:=k) t
  have he : Integrable e μ := Integrable.of_integral_ne_zero (by
    rw [show (∫ x,e x ∂μ)=1 from integral_crossoverConeRadialHeatTangentTilt_eq_one k ht]
    exact one_ne_zero)
  have he' : Integrable (ENNReal.ofReal ∘ e) μ := by
    refine ⟨(ENNReal.continuous_ofReal.comp
      (continuous_crossoverConeRadialHeatTangentTilt_fixed_time k t)).aestronglyMeasurable,?_⟩
    change (∫⁻ y, ENNReal.ofReal (e y) ∂μ)<⊤
    rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ (crossoverConeRadialHeatTangentTilt_nonneg t))]
    exact ENNReal.ofReal_lt_top
  change (∫ y,|e y-1| ∂μ)=tvDist (μ.withDensity (ENNReal.ofReal ∘ e)) μ
  rw [tvDist_withDensity_self_eq_integral he']
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  change |e y-1| = |1-(ENNReal.ofReal (e y)).toReal|
  rw [ENNReal.toReal_ofReal (crossoverConeRadialHeatTangentTilt_nonneg t y),abs_sub_comm]

theorem tendsto_tvDist_crossoverConeIdentityRadialHeatLaw_tangent (k : ℕ)
    {t : ℕ→ℝ} (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
        ((crossoverConeIdentityRadialHeatLaw (k:=k) (ht n) : Measure Y[k]).map
          (fun y i ↦ (Real.sqrt (t n))⁻¹*y i))
        (ginibreWeylGaussianLaw k))
      atTop (𝓝 0) := by
  have h : Tendsto t atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀,Eventually.of_forall ht⟩
  refine ((tendsto_tvDist_crossoverConeRadialHeatTangentTilt k).comp h).congr fun n ↦ ?_
  exact congrArg (fun μ : Measure Y[k] ↦ tvDist μ (ginibreWeylGaussianLaw k))
    (map_crossoverConeIdentityRadialHeatLaw_tangent (k:=k) (ht n)).symm

end NHBandPoisson
