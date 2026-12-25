module

public import NHBandPoisson.GinibreRetainedAngularProductTransport
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Signed angular identities for continuous tests extend to integrable
measurable tests with independent frame and radial variables. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal

namespace NHBandPoisson

private theorem integral_signedWeight_parts
    {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : Measure Z}
      {w : Z→ℝ} (hw : Measurable w) {A : Z→E} (hA : AEStronglyMeasurable A ρ)
      (hI : Integrable (fun z ↦ w z • A z) ρ) :
      Integrable A (ρ.withDensity (fun z ↦ ENNReal.ofReal (w z))) ∧
      Integrable A (ρ.withDensity (fun z ↦ ENNReal.ofReal (-w z))) ∧
      (∫ z,w z • A z ∂ρ)=
        (∫ z,A z ∂ρ.withDensity (fun z ↦ ENNReal.ofReal (w z))) -
          (∫ z,A z ∂ρ.withDensity (fun z ↦ ENNReal.ofReal (-w z))) := by
  let u (z : Z) := (ENNReal.ofReal (w z)).toReal
  let v (z : Z) := (ENNReal.ofReal (-w z)).toReal
  have hu : Measurable u := hw.ennreal_ofReal.ennreal_toReal
  have hv : Measurable v := hw.neg.ennreal_ofReal.ennreal_toReal
  have hu₀ (z : Z) : u z= max (w z) 0 := ENNReal.toReal_ofReal'
  have hv₀ (z : Z) : v z= max (-w z) 0 := ENNReal.toReal_ofReal'
  have hRel (z : Z) : u z - v z = w z := by
    rw [hu₀,hv₀]
    by_cases hz : 0≤w z
    · rw [max_eq_left hz,max_eq_right (neg_nonpos.mpr hz),sub_zero]
    · rw [max_eq_right (le_of_not_ge hz),max_eq_left (by linarith),zero_sub,neg_neg]
  have hU : Integrable (fun z ↦ u z • A z) ρ := hI.norm.mono' (hu.aestronglyMeasurable.smul hA)
    (ae_of_all _ fun z ↦ by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by rw [ENNReal.toReal_ofReal']; exact max_le (le_abs_self _) (abs_nonneg _))
        (norm_nonneg _))
  have hV : Integrable (fun z ↦ v z • A z) ρ := hI.norm.mono' (hv.aestronglyMeasurable.smul hA)
    (ae_of_all _ fun z ↦ by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by rw [ENNReal.toReal_ofReal']; exact max_le (neg_le_abs _) (abs_nonneg _))
        (norm_nonneg _))
  let hTop (w : Z→ℝ) : ∀ᵐ z ∂ρ, ENNReal.ofReal (w z)<⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨(integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (hTop w)).mpr hU,
    (integrable_withDensity_iff_integrable_smul' hw.neg.ennreal_ofReal (hTop (-w))).mpr hV,?_⟩
  have hNeg : Measurable (fun z ↦ ENNReal.ofReal (-w z)) := hw.neg.ennreal_ofReal
  have hIu : (∫ z,A z ∂ρ.withDensity (fun z ↦ ENNReal.ofReal (w z)))=
      ∫ z,u z • A z ∂ρ :=
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (hTop w) A
  have hIv : (∫ z,A z ∂ρ.withDensity (fun z ↦ ENNReal.ofReal (-w z)))=
      ∫ z,v z • A z ∂ρ :=
    integral_withDensity_eq_integral_toReal_smul hNeg (hTop (-w)) A
  rw [hIu,hIv,← integral_sub hU hV]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    change w z • A z=u z • A z-v z • A z
    rw [← sub_smul,hRel])

private theorem withDensity_pos_le_of_balance {X : Type*} [MeasurableSpace X]
    (μ ρ κ : Measure X) (f : X→ℝ) (hf : Measurable f)
    (hBalance : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) + ρ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (-f x)) + κ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x))≤κ := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let N := μ.withDensity (fun x ↦ ENNReal.ofReal (-f x))
  let A : Set X := {x | 0≤f x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have hN : N A=0 := by
    unfold N
    rw [withDensity_apply _ hA]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hA (μ:=μ)] with x hx
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)
  have hP : P Aᶜ=0 := by
    unfold P
    rw [withDensity_apply _ hA.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hA.compl (μ:=μ)] with x hx
    exact ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)
  have hNP : N.restrict A=0 := Measure.restrict_eq_zero.mpr hN
  have hPP : P.restrict A=P := Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  have ht := congrArg (fun m : Measure X ↦ m.restrict A) hBalance
  change (P+ρ).restrict A=(N+κ).restrict A at ht
  rw [Measure.restrict_add,Measure.restrict_add,hPP,hNP,zero_add] at ht
  calc
    P ≤ P+ρ.restrict A := Measure.le_iff'.mpr fun s ↦ by
      rw [Measure.add_apply]
      exact le_self_add
    _ = κ.restrict A := ht
    _ ≤ κ := Measure.restrict_le_self

private theorem integral_signedWeight_prod_transport
    {X Y S E : Type*} [TopologicalSpace X] [HasOuterApproxClosed X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ : Measure X) (η : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (ν : Measure S) [SFinite ν] (T : Y→X) (hT : Measurable T)
    (f : X→ℝ) (g : Y→ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfI : Integrable f μ) (hgI : Integrable g η)
    (hEq : ∀ φ : X→ᵇℝ,(∫ x,f x*φ x ∂μ)=∫ y,g y*φ (T y) ∂η)
    (F : S×X→E) (hF : Measurable F)
    (hFη : Integrable (fun y : S×Y ↦ g y.2 • F (y.1,T y.2)) (ν.prod η)) :
    Integrable (fun x : S×X ↦ f x.2 • F x) (ν.prod μ) ∧
    (∫ x : S×X,f x.2 • F x ∂ν.prod μ)=∫ y : S×Y,g y.2 • F (y.1,T y.2) ∂ν.prod η := by
  let μPos := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let μNeg := μ.withDensity (fun x ↦ ENNReal.ofReal (-f x))
  let ηPos := η.withDensity (fun y ↦ ENNReal.ofReal (g y))
  let ηNeg := η.withDensity (fun y ↦ ENNReal.ofReal (-g y))
  let _ : IsFiniteMeasure μPos := isFiniteMeasure_withDensity_ofReal hfI.2
  let _ : IsFiniteMeasure μNeg := isFiniteMeasure_withDensity_ofReal hfI.neg.2
  let _ : IsFiniteMeasure ηPos := isFiniteMeasure_withDensity_ofReal hgI.2
  let _ : IsFiniteMeasure ηNeg := isFiniteMeasure_withDensity_ofReal hgI.neg.2
  have hBalanced : μPos + ηNeg.map T = μNeg + ηPos.map T := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have hφ : Integrable φ μPos := BoundedContinuousFunction.integrable μPos φ
    have hφ' : Integrable φ μNeg := BoundedContinuousFunction.integrable μNeg φ
    have hφM := φ.continuous.aestronglyMeasurable (μ:=μ)
    have hφT := (φ.continuous.measurable.comp hT).aestronglyMeasurable (μ:=η)
    have h₁ := (integral_signedWeight_parts hf hφM
      (hfI.mul_bdd hφM (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x))).2.2
    have h₂ := (integral_signedWeight_parts hg hφT
      (hgI.mul_bdd hφT (ae_of_all _ fun y ↦ φ.norm_coe_le_norm (T y)))).2.2
    rw [integral_add_measure hφ (BoundedContinuousFunction.integrable _ φ),
      integral_add_measure hφ' (BoundedContinuousFunction.integrable _ φ),
      integral_map hT.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_map hT.aemeasurable φ.continuous.aestronglyMeasurable]
    change (∫ x,f x*φ x ∂μ)=(∫ x,φ x ∂μPos)-(∫ x,φ x ∂μNeg) at h₁
    change (∫ y,g y*φ (T y) ∂η)=(∫ y,φ (T y) ∂ηPos)-(∫ y,φ (T y) ∂ηNeg) at h₂
    change (∫ x,φ x ∂μPos)+(∫ y,φ (T y) ∂ηNeg)=
      (∫ x,φ x ∂μNeg)+(∫ y,φ (T y) ∂ηPos)
    linarith only [h₁,h₂,hEq φ]
  let R : S×Y→S×X := Prod.map id T
  have hR : Measurable R := measurable_fst.prodMk (hT.comp measurable_snd)
  have hSplitη := integral_signedWeight_parts (hg.comp measurable_snd) (hF.comp hR).aestronglyMeasurable hFη
  simp only [Function.comp_apply] at hSplitη
  have hμPos : ν.prod μPos=(ν.prod μ).withDensity (fun x ↦ ENNReal.ofReal (f x.2)) :=
    prod_withDensity_right hf.ennreal_ofReal
  have hμNeg : ν.prod μNeg=(ν.prod μ).withDensity (fun x ↦ ENNReal.ofReal (-f x.2)) :=
    prod_withDensity_right (hf.neg.ennreal_ofReal)
  have hηPos : ν.prod ηPos=(ν.prod η).withDensity (fun y ↦ ENNReal.ofReal (g y.2)) :=
    prod_withDensity_right hg.ennreal_ofReal
  have hηNeg : ν.prod ηNeg=(ν.prod η).withDensity (fun y ↦ ENNReal.ofReal (-g y.2)) :=
    prod_withDensity_right (hg.neg.ennreal_ofReal)
  rw [← hηPos,← hηNeg] at hSplitη
  have hMap (ρ : Measure Y) [SFinite ρ] : (ν.prod ρ).map R=ν.prod (ρ.map T) := by
    rw [← Measure.map_prod_map ν ρ measurable_id hT,Measure.map_id]
  have hP : Integrable F (ν.prod (ηPos.map T)) := by
    rw [← hMap ηPos]
    exact (integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable).mpr hSplitη.1
  have hN : Integrable F (ν.prod (ηNeg.map T)) := by
    rw [← hMap ηNeg]
    exact (integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable).mpr hSplitη.2.1
  have hMP : μPos≤ηPos.map T := withDensity_pos_le_of_balance μ _ _ f hf hBalanced
  have hMN : μNeg≤ηNeg.map T := by
    apply withDensity_pos_le_of_balance μ _ _ (fun x ↦ -f x) hf.neg
    simpa only [neg_neg] using hBalanced.symm
  have hp := hP.mono_measure (Measure.prod_mono le_rfl hMP)
  have hn := hN.mono_measure (Measure.prod_mono le_rfl hMN)
  rw [hμPos] at hp
  rw [hμNeg] at hn
  let w (x : S×X) := f x.2
  have hw : Measurable w := hf.comp measurable_snd
  have hnM : Measurable (fun x : S×X ↦ ENNReal.ofReal (-w x)) := hw.neg.ennreal_ofReal
  have hpI := (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hp
  have hnI := (integrable_withDensity_iff_integrable_smul' hnM
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hn
  have hFμ : Integrable (fun x : S×X ↦ f x.2 • F x) (ν.prod μ) := by
    refine (hpI.sub hnI).congr (ae_of_all _ fun x ↦ ?_)
    change (ENNReal.ofReal (w x)).toReal • F x -
      (ENNReal.ofReal (-w x)).toReal • F x=w x • F x
    rw [← sub_smul,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
    congr 1
    by_cases h : 0≤w x
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith),zero_sub,neg_neg]
  refine ⟨hFμ,?_⟩
  have hSplitμ := integral_signedWeight_parts hw hF.aestronglyMeasurable hFμ
  change Integrable F ((ν.prod μ).withDensity (fun x ↦ ENNReal.ofReal (f x.2))) ∧
    Integrable F ((ν.prod μ).withDensity (fun x ↦ ENNReal.ofReal (-f x.2))) ∧
    ((∫ x : S×X,f x.2 • F x ∂ν.prod μ)=
      (∫ x,F x ∂(ν.prod μ).withDensity (fun x ↦ ENNReal.ofReal (f x.2))) -
      (∫ x,F x ∂(ν.prod μ).withDensity (fun x ↦ ENNReal.ofReal (-f x.2)))) at hSplitμ
  rw [← hμPos,← hμNeg] at hSplitμ
  have hEqProd := congrArg (fun ρ ↦ ∫ z,F z ∂ν.prod ρ) hBalanced
  rw [Measure.prod_add,Measure.prod_add,integral_add_measure hSplitμ.1 hN,
    integral_add_measure hSplitμ.2.1 hP,← hMap ηPos,← hMap ηNeg,
    integral_map hR.aemeasurable hF.aestronglyMeasurable,
    integral_map hR.aemeasurable hF.aestronglyMeasurable] at hEqProd
  change (∫ x : S×X,f x.2 • F x ∂ν.prod μ)=∫ y : S×Y,g y.2 • F (R y) ∂ν.prod η
  rw [hSplitμ.2.2,hSplitη.2.2]
  exact sub_eq_sub_iff_add_eq_add.mpr (hEqProd.trans (add_comm _ _))

private theorem integrable_complexWeight_component {A : Type*} [MeasurableSpace A] {ρ : Measure A} {u v : A→ℂ}
      (hu : Measurable u) (hv : Measurable v) (hUV : Integrable (fun x ↦ u x*v x) ρ)
      (K : ℂ→L[ℝ]ℝ) (hK : ∀ z,|K z|≤‖z‖) :
      Integrable (fun x ↦ K (u x) • v x) ρ := by
  refine hUV.norm.mono' ((K.continuous.measurable.comp hu).aestronglyMeasurable.smul
    hv.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  change ‖K (u x) • v x‖≤‖u x*v x‖
  rw [norm_smul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

private theorem integral_complexWeight_component_test {A : Type*} [MeasurableSpace A] {ρ : Measure A}
      {u : A→ℂ} (hu : Integrable u ρ) {a : A→ℝ} (ha : Measurable a)
      {b : ℝ} (hb : ∀ x,‖a x‖≤b) (K : ℂ→L[ℝ]ℝ) :
      (∫ x,K (u x)*a x ∂ρ)=K (∫ x,u x*(a x:ℂ) ∂ρ) := by
  have hA : Integrable (fun x ↦ u x*(a x:ℂ)) ρ :=
    hu.mul_bdd (c:=b) (Complex.measurable_ofReal.comp ha).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Complex.norm_real] using hb x)
  rw [← K.integral_comp_comm hA]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    change K (u x)*a x=K (u x*(a x:ℂ))
    rw [mul_comm (u x),← Complex.real_smul,map_smul,smul_eq_mul,mul_comm])

private theorem integral_complexWeight_add_parts {A : Type*} [MeasurableSpace A] {ρ : Measure A} {u v : A→ℂ}
      (hu : Measurable u) (hv : Measurable v) (hUV : Integrable (fun x ↦ u x*v x) ρ) :
      (∫ x,u x*v x ∂ρ)=(∫ x,(u x).re • v x ∂ρ)+Complex.I*(∫ x,(u x).im • v x ∂ρ) := by
  have hR : Integrable (fun x ↦ (u x).re • v x) ρ :=
    integrable_complexWeight_component hu hv hUV Complex.reCLM Complex.abs_re_le_norm
  have hI' : Integrable (fun x ↦ (u x).im • v x) ρ :=
    integrable_complexWeight_component hu hv hUV Complex.imCLM Complex.abs_im_le_norm
  rw [← integral_const_mul,← integral_add hR (hI'.const_mul Complex.I)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    change u x*v x=(u x).re • v x+Complex.I*((u x).im • v x)
    rw [Complex.real_smul,Complex.real_smul,← mul_assoc,mul_comm Complex.I,← add_mul,Complex.re_add_im])

set_option maxHeartbeats 6000000 in
theorem integral_ginibre_complexWeight_prod_transport
    {X Y S : Type*} [TopologicalSpace X] [HasOuterApproxClosed X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    (μ : Measure X) (η : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (ν : Measure S) [SFinite ν] (T : Y→X) (hT : Measurable T)
    (f : X→ℂ) (g : Y→ℂ) (hf : Measurable f) (hg : Measurable g)
    (hfI : Integrable f μ) (hgI : Integrable g η)
    (hEq : ∀ φ : X→ᵇℝ,(∫ x,f x*(φ x:ℂ) ∂μ)=∫ y,g y*(φ (T y):ℂ) ∂η)
    (F : S×X→ℂ) (hF : Measurable F)
    (hFη : Integrable (fun y : S×Y ↦ g y.2 * F (y.1,T y.2)) (ν.prod η)) :
    Integrable (fun x : S×X ↦ f x.2 * F x) (ν.prod μ) ∧
    (∫ x : S×X,f x.2 * F x ∂ν.prod μ)=∫ y : S×Y,g y.2 * F (y.1,T y.2) ∂ν.prod η := by
  let G (y : S×Y) := F (y.1,T y.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (hT.comp measurable_snd))
  have hPart (K : ℂ→L[ℝ]ℝ) (hK : ∀ z,|K z|≤‖z‖) :
      Integrable (fun x : S×X ↦ K (f x.2) • F x) (ν.prod μ) ∧
      (∫ x : S×X,K (f x.2) • F x ∂ν.prod μ)=
        ∫ y : S×Y,K (g y.2) • G y ∂ν.prod η := by
    refine integral_signedWeight_prod_transport μ η ν T hT
      (K ∘ f) (K ∘ g) (K.continuous.measurable.comp hf) (K.continuous.measurable.comp hg)
      (K.integrable_comp hfI) (K.integrable_comp hgI) ?_ F hF
      (integrable_complexWeight_component (hg.comp measurable_snd) hG hFη K hK)
    intro φ
    change (∫ x,K (f x)*φ x ∂μ)=∫ y,K (g y)*φ (T y) ∂η
    calc
      _ = K (∫ x,f x*(φ x:ℂ) ∂μ) :=
        integral_complexWeight_component_test hfI φ.continuous.measurable φ.norm_coe_le_norm K
      _ = K (∫ y,g y*(φ (T y):ℂ) ∂η) := congrArg K (hEq φ)
      _ = _ := (integral_complexWeight_component_test hgI
        (φ.continuous.measurable.comp hT) (fun y ↦ φ.norm_coe_le_norm (T y)) K).symm
  have hRe := hPart Complex.reCLM Complex.abs_re_le_norm
  have hIm := hPart Complex.imCLM Complex.abs_im_le_norm
  have hFμ : Integrable (fun x : S×X ↦ f x.2*F x) (ν.prod μ) := by
    refine (hRe.1.add (hIm.1.const_mul Complex.I)).congr (ae_of_all _ fun x ↦ ?_)
    change (f x.2).re • F x+Complex.I*((f x.2).im • F x)=f x.2*F x
    rw [Complex.real_smul,Complex.real_smul,← mul_assoc,mul_comm Complex.I,← add_mul,Complex.re_add_im]
  refine ⟨hFμ,?_⟩
  change (∫ x : S×X,f x.2 * F x ∂ν.prod μ)=∫ y : S×Y,g y.2 * G y ∂ν.prod η
  calc
    _ = (∫ x : S×X,(f x.2).re • F x ∂ν.prod μ) +
        Complex.I*(∫ x : S×X,(f x.2).im • F x ∂ν.prod μ) :=
      integral_complexWeight_add_parts (hf.comp measurable_snd) hF hFμ
    _ = (∫ y : S×Y,(g y.2).re • G y ∂ν.prod η) +
        Complex.I*(∫ y : S×Y,(g y.2).im • G y ∂ν.prod η) :=
      congrArg₂ (fun x y : ℂ ↦ x+Complex.I*y) hRe.2 hIm.2
    _ = _ := (integral_complexWeight_add_parts (hg.comp measurable_snd) hG hFη).symm

end NHBandPoisson
