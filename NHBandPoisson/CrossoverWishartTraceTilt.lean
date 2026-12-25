module

public import NHBandPoisson.CrossoverWishartTraceLimit
public import NHBandPoisson.PoissonNearestGapCoordinateLaw
public import NHBandPoisson.ProductGaussianSlices

/-! A real linear trace weight changes only the rate of the underlying
circular Gaussians, so the entire tilted radius is again Wishart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem pi_withDensity_product {I E : Type*} [Fintype I] [MeasurableSpace E]
    (μ : I→Measure E) [∀ i,IsProbabilityMeasure (μ i)] (f : I→E→ℝ≥0∞)
    (hf : ∀ i,Measurable (f i)) (hfin : ∀ i,IsFiniteMeasure ((μ i).withDensity (f i))) :
    (Measure.pi μ).withDensity (fun x ↦ ∏ i,f i (x i))=
      Measure.pi (fun i ↦ (μ i).withDensity (f i)) := by
  classical
  let _ := hfin
  symm
  apply Measure.pi_eq
  intro U hU
  have hmeas : MeasurableSet (Set.univ.pi U) := MeasurableSet.univ_pi hU
  rw [withDensity_apply _ hmeas,← lintegral_indicator hmeas]
  have heq : (Set.univ.pi U).indicator (fun x ↦ ∏ i,f i (x i))=
      fun x ↦ ∏ i,(U i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x∈Set.univ.pi U
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦
        (indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      have hn : ¬∀ i,x i∈U i := fun h ↦ hx (fun i _ ↦ h i)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  let d (i : I) := (U i).indicator (f i)
  let D (i : I) (x : I→E) := d i (x i)
  have hd (i : I) : Measurable (d i) := (hf i).indicator (hU i)
  have hD (i : I) : Measurable (D i) := (hd i).comp (measurable_pi_apply i)
  have hInd : iIndepFun D (Measure.pi μ) := iIndepFun_pi (fun i ↦ (hd i).aemeasurable)
  rw [heq]
  change (∫⁻ x,∏ i,D i x ∂Measure.pi μ)=_
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ D hInd hD]
  apply Finset.prod_congr rfl
  intro i _
  rw [(measurePreserving_eval (μ:=μ) i).lintegral_comp (hd i)]
  change (∫⁻ y,d i y ∂μ i)=_
  rw [show d i=(U i).indicator (f i) from rfl,lintegral_indicator (hU i),withDensity_apply _ (hU i)]

private theorem circularGaussian_traceTilt {w u : ℝ≥0} (hw : 0<w) (hu : 0<u) :
    (circularGaussian ((2*w)⁻¹)).withDensity
      (fun z ↦ ENNReal.ofReal (Real.exp (((w:ℝ)-u)*‖z‖^2)))=
        ENNReal.ofReal ((w:ℝ)/u) • circularGaussian ((2*u)⁻¹) := by
  let s : ℝ≥0 := (2*w)⁻¹
  let t : ℝ≥0 := (2*u)⁻¹
  let F (z : ℂ) := ENNReal.ofReal (Real.exp (((w:ℝ)-u)*‖z‖^2))
  have hs : 0<s := by dsimp only [s]; positivity
  have ht : 0<t := by dsimp only [t]; positivity
  have hw' : 0<(w:ℝ) := hw
  have hu' : 0<(u:ℝ) := hu
  have hF : Measurable F := ((continuous_norm.pow 2).const_mul ((w:ℝ)-u)).rexp.measurable.ennreal_ofReal
  change (circularGaussian s).withDensity F=ENNReal.ofReal ((w:ℝ)/u) • circularGaussian t
  rw [circularGaussian_eq_withDensity hs.ne',circularGaussian_eq_withDensity ht.ne',
    ← withDensity_mul _ (measurable_circularGaussianDensity _) hF,
    ← withDensity_smul _ (measurable_circularGaussianDensity _)]
  congr 1
  funext z
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  rw [circularGaussianDensity_eq_radial hs,circularGaussianDensity_eq_radial ht]
  unfold F
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hws : 2*(s:ℝ)=(w:ℝ)⁻¹ := by
    simp only [s,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat]
    field_simp [hw'.ne']
  have hut : 2*(t:ℝ)=(u:ℝ)⁻¹ := by
    simp only [t,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat]
    field_simp [hu'.ne']
  rw [show 2*Real.pi*(s:ℝ)=Real.pi*(w:ℝ)⁻¹ by rw [← hws]; ring,
    show 2*Real.pi*(t:ℝ)=Real.pi*(u:ℝ)⁻¹ by rw [← hut]; ring,hws,hut,
    mul_assoc,← Real.exp_add]
  rw [show -‖z‖^2/(w:ℝ)⁻¹+((w:ℝ)-u)*‖z‖^2=-‖z‖^2/(u:ℝ)⁻¹ by simp only [div_inv_eq_mul]; ring]
  have hScale : (Real.pi*(w:ℝ)⁻¹)⁻¹=((w:ℝ)/u)*(Real.pi*(u:ℝ)⁻¹)⁻¹ := by
    simp only [_root_.mul_inv_rev,inv_inv]
    field_simp [hu'.ne']
  rw [hScale,mul_assoc]

private theorem pi_circularGaussian_traceTilt {I : Type*} [Fintype I]
    {w u : ℝ≥0} (hw : 0<w) (hu : 0<u) :
    (Measure.pi (fun _ : I ↦ circularGaussian ((2*w)⁻¹))).withDensity
      (fun z ↦ ENNReal.ofReal (Real.exp (((w:ℝ)-u)*(∑ i,‖z i‖^2))))=
        (ENNReal.ofReal ((w:ℝ)/u))^(Fintype.card I) •
          Measure.pi (fun _ : I ↦ circularGaussian ((2*u)⁻¹)) := by
  let F (z : ℂ) := ENNReal.ofReal (Real.exp (((w:ℝ)-u)*‖z‖^2))
  let C := ENNReal.ofReal ((w:ℝ)/u)
  have hF : Measurable F := ((continuous_norm.pow 2).const_mul ((w:ℝ)-u)).rexp.measurable.ennreal_ofReal
  have hTilt : ((circularGaussian ((2*w)⁻¹)).withDensity F)=C • circularGaussian ((2*u)⁻¹) :=
    circularGaussian_traceTilt hw hu
  have hf : IsFiniteMeasure ((circularGaussian ((2*w)⁻¹)).withDensity F) := by
    rw [hTilt]
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  simp_rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  rw [pi_withDensity_product _ (fun _ : I ↦ F) (fun _ ↦ hF) (fun _ ↦ hf)]
  simp_rw [hTilt]
  rw [pi_smul_finite_measures _ (fun _ : I ↦ C) (fun _ ↦ ENNReal.ofReal_ne_top),
    Finset.prod_const,Finset.card_univ]

private theorem wishartGaussianArray_traceTilt (k r : ℕ)
    {w u : ℝ≥0} (hw : 0<w) (hu : 0<u) :
    (circularGaussianRowArrayLaw (Fin k) (Fin r) ((2*w)⁻¹)).withDensity
      (fun X ↦ ENNReal.ofReal (Real.exp (((w:ℝ)-u)*(∑ i : Fin k,∑ j : Fin r,‖X i j‖^2))))=
        (ENNReal.ofReal ((w:ℝ)/u))^(k*r) • circularGaussianRowArrayLaw (Fin k) (Fin r) ((2*u)⁻¹) := by
  let F (z : Fin r→ℂ) := ENNReal.ofReal (Real.exp (((w:ℝ)-u)*(∑ j,‖z j‖^2)))
  let C := ENNReal.ofReal ((w:ℝ)/u)
  have hSum : Continuous (fun z : Fin r→ℂ ↦ ∑ j,‖z j‖^2) :=
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).norm.pow 2
  have hF : Measurable F := (hSum.const_mul ((w:ℝ)-u)).rexp.measurable.ennreal_ofReal
  have hTilt : ((Measure.pi (fun _ : Fin r ↦ circularGaussian ((2*w)⁻¹))).withDensity F)=
      C^r • Measure.pi (fun _ : Fin r ↦ circularGaussian ((2*u)⁻¹)) := by
    simpa only [Fintype.card_fin] using pi_circularGaussian_traceTilt (I:=Fin r) hw hu
  have hf : IsFiniteMeasure ((Measure.pi (fun _ : Fin r ↦ circularGaussian ((2*w)⁻¹))).withDensity F) := by
    rw [hTilt]
    exact Measure.smul_finite _
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  change (Measure.pi (fun _ : Fin k ↦ Measure.pi (fun _ : Fin r ↦ circularGaussian ((2*w)⁻¹)))).withDensity
    (fun X ↦ ENNReal.ofReal (Real.exp (((w:ℝ)-u)*(∑ i,∑ j,‖X i j‖^2))))=
      C^(k*r) • Measure.pi (fun _ : Fin k ↦ Measure.pi (fun _ : Fin r ↦ circularGaussian ((2*u)⁻¹)))
  rw [show (fun X : Fin k→Fin r→ℂ ↦
      ENNReal.ofReal (Real.exp (((w:ℝ)-u)*(∑ i,∑ j,‖X i j‖^2))))=(fun X ↦ ∏ i,F (X i)) from by
    funext X
    rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]]
  rw [pi_withDensity_product _ (fun _ : Fin k ↦ F) (fun _ ↦ hF) (fun _ ↦ hf)]
  simp_rw [hTilt]
  rw [pi_smul_finite_measures _ (fun _ : Fin k ↦ C^r) (fun _ ↦ ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm r k]

theorem ginibreScaledWishartLaw_withDensity_trace (k r : ℕ)
    {w u : ℝ≥0} (hw : 0<w) (hu : 0<u) :
    (ginibreScaledWishartLaw w r k).withDensity
      (fun R ↦ ENNReal.ofReal (Real.exp (((w:ℝ)-u)*R.trace.re)))=
        (ENNReal.ofReal ((w:ℝ)/u))^(k*r) • ginibreScaledWishartLaw u r k := by
  let D (R : Matrix (Fin k) (Fin k) ℂ) :=
    ENNReal.ofReal (Real.exp (((w:ℝ)-u)*R.trace.re))
  have hD : Measurable D :=
    ((Complex.continuous_re.comp continuous_id.matrix_trace).const_mul ((w:ℝ)-u)).rexp.measurable.ennreal_ofReal
  change (ginibreScaledWishartLaw w r k).withDensity D=_
  rw [ginibreScaledWishartLaw_eq_gaussianGram w hw,ginibreScaledWishartLaw_eq_gaussianGram u hu,
    ← map_withDensity_comp_measurable _ continuous_complexWishartColumnGram.measurable hD]
  rw [show (fun X : Matrix (Fin k) (Fin r) ℂ ↦ D (complexWishartColumnGram X))=
      (fun X ↦ ENNReal.ofReal (Real.exp (((w:ℝ)-u)*(∑ i : Fin k,∑ j : Fin r,‖X i j‖^2)))) from by
    funext X
    unfold D complexWishartColumnGram
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
    congr 3
    simp only [directionLengthSq,Matrix.transpose_apply]
    exact Finset.sum_comm]
  rw [wishartGaussianArray_traceTilt k r hw hu,Measure.map_smul _ continuous_complexWishartColumnGram.measurable.aemeasurable]

theorem ginibreScaledWishartField_withDensity_centeredTrace
    {J : Type*} [Fintype J] {k W : ℕ} (hk : 0<k) (hW : 0<W)
    {a : ℝ} (ha : a<(W:ℝ)) :
    (Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)).withDensity
      (fun R ↦ ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R)))=
        ENNReal.ofReal (Real.exp (crossoverWishartTraceLog k W (Fintype.card J) a)) •
          Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw ((W:ℝ)-a) W k) := by
  let M := Matrix (Fin k) (Fin k) ℂ
  let w : ℝ≥0 := W
  let u : ℝ≥0 := ⟨(W:ℝ)-a, (sub_pos.mpr ha).le⟩
  let μ := ginibreScaledWishartLaw w W k
  let ν := ginibreScaledWishartLaw u W k
  let D (R : M) := ENNReal.ofReal (Real.exp (a*R.trace.re))
  let E := ENNReal.ofReal (Real.exp (-a*(k:ℝ)*(Fintype.card J:ℝ)))
  let B := ENNReal.ofReal ((w:ℝ)/u)^(k*W)
  have hw : 0<w := by
    change 0<(W:ℝ≥0)
    exact_mod_cast hW
  have hu : 0<u := sub_pos.mpr ha
  have hμ : IsProbabilityMeasure μ := by
    unfold μ
    rw [ginibreScaledWishartLaw_eq_gaussianGram _ hw]
    infer_instance
  have hν : IsProbabilityMeasure ν := by
    unfold ν
    rw [ginibreScaledWishartLaw_eq_gaussianGram _ hu]
    infer_instance
  have hD : Measurable D :=
    ((Complex.continuous_re.comp continuous_id.matrix_trace).const_mul a).rexp.measurable.ennreal_ofReal
  have hWeight : (fun R : J→M ↦ ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R)))=
      E • (fun R ↦ ∏ j,D (R j)) := by
    funext R
    simp only [Pi.smul_apply,smul_eq_mul,E,D]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    unfold ginibreWishartFieldCenteredTrace ginibreWishartCenteredTrace
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
    ring
  have hTilt : μ.withDensity D=B • ν := by
    have he : (w:ℝ)-(u:ℝ)=a := by
      change (W:ℝ)-((W:ℝ)-a)=a
      ring
    simpa only [μ,ν,D,B,he] using ginibreScaledWishartLaw_withDensity_trace k W hw hu
  have hB : B≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hFin : IsFiniteMeasure (μ.withDensity D) := by
    rw [hTilt]
    exact Measure.smul_finite _ hB
  have hProd : Measurable (fun R : J→M ↦ ∏ j,D (R j)) :=
    Finset.measurable_fun_prod _ (fun _ _ ↦ hD.comp (measurable_pi_apply _))
  let P := Measure.pi (fun _ : J ↦ μ)
  let Q := Measure.pi (fun _ : J ↦ ν)
  have hQ : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have hEq : P.withDensity (fun R ↦ ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R)))=
      (E*B^(Fintype.card J)) • Q := by
    change _=_ • Measure.pi (fun _ : J ↦ ν)
    rw [hWeight,withDensity_smul _ hProd,pi_withDensity_product _ (fun _ : J ↦ D)
      (fun _ ↦ hD) (fun _ ↦ hFin)]
    simp_rw [hTilt]
    rw [pi_smul_finite_measures _ (fun _ : J ↦ B) (fun _ ↦ hB),
      Finset.prod_const,Finset.card_univ,smul_smul]
  have hMass := congrArg (fun m : Measure (J→M) ↦ m Set.univ) hEq
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at hMass
  change (∫⁻ R : J→M, ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R))
    ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))=_ at hMass
  rw [lintegral_exp_ginibreWishartFieldCenteredTrace_eq hk hW ha] at hMass
  rw [← hMass] at hEq
  exact hEq

theorem map_ginibreScaledWishartLaw_rate_change {w u : ℝ} (hw : 0<w) (hu : 0<u)
    (k r : ℕ) :
    (ginibreScaledWishartLaw w r k).map
      (fun R ↦ (w/u:ℝ) • R)=ginibreScaledWishartLaw u r k := by
  let S := fun R : Matrix (Fin k) (Fin k) ℂ ↦ w⁻¹ • R
  let T := fun R : Matrix (Fin k) (Fin k) ℂ ↦ (w/u) • R
  have hS : Measurable S := measurable_const_smul w⁻¹
  have hT : Measurable T := measurable_const_smul (w/u)
  unfold ginibreScaledWishartLaw
  rw [Measure.map_map hT hS]
  congr 1
  funext R
  change (w/u) • (w⁻¹ • R)=u⁻¹ • R
  rw [smul_smul,show (w/u)*w⁻¹=u⁻¹ by field_simp [hw.ne',hu.ne']]

theorem map_ginibreScaledWishartField_rate_change {J : Type*} [Fintype J]
    {w u : ℝ} (hw : 0<w) (hu : 0<u) (k r : ℕ) :
    (Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w r k)).map
      (fun R j ↦ (w/u:ℝ) • R j)=Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw u r k) := by
  have hP : IsProbabilityMeasure (ginibreScaledWishartLaw w r k) :=
    (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw r k)
      (measurable_const_smul w⁻¹).aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_const_smul (w/u)).aemeasurable)]
  simp_rw [map_ginibreScaledWishartLaw_rate_change hw hu]

theorem lintegral_ginibreScaledWishartField_centeredTrace_mul_test
    {J : Type*} [Fintype J] {k W : ℕ} (hk : 0<k) (hW : 0<W)
    {a : ℝ} (ha : a<(W:ℝ))
    (f : (J→Matrix (Fin k) (Fin k) ℂ)→ℝ≥0∞) (hf : Measurable f) :
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)
    (∫⁻ R, ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R))*f R ∂μ)=
      ENNReal.ofReal (Real.exp (crossoverWishartTraceLog k W (Fintype.card J) a))*
        ∫⁻ R, f (fun j ↦ ((W:ℝ)/((W:ℝ)-a)) • R j) ∂μ := by
  intro μ
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hu : 0<(W:ℝ)-a := sub_pos.mpr ha
  let d (R : J→Matrix (Fin k) (Fin k) ℂ) :=
    ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R))
  have hd : Measurable d :=
    (Real.measurable_exp.comp (measurable_ginibreWishartFieldCenteredTrace.const_mul a)).ennreal_ofReal
  change (∫⁻ R,(d*f) R ∂μ)=_
  rw [← lintegral_withDensity_eq_lintegral_mul _ hd hf,
    ginibreScaledWishartField_withDensity_centeredTrace hk hW ha,lintegral_smul_measure,
    ← map_ginibreScaledWishartField_rate_change (J:=J) hW' hu k W]
  have hT : Measurable (fun R : J→Matrix (Fin k) (Fin k) ℂ ↦
      fun j ↦ ((W:ℝ)/((W:ℝ)-a)) • R j) :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_const_smul ((W:ℝ)/((W:ℝ)-a))).comp (measurable_pi_apply j)
  rw [lintegral_map hf hT,smul_eq_mul]

end NHBandPoisson
