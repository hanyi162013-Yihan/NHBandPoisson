module

public import NHBandPoisson.CrossoverSourceJointTiltedTests
public import Mathlib.MeasureTheory.Integral.Prod

/-! A test error uniformly small on compact path sets can be integrated
against the tight absolute weight of the two translated reference factors. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ENNReal

namespace NHBandPoisson

theorem measurable_crossoverSource_movingSlice
    {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    (ν : Measure A) [SFinite ν] (p : A→Y) (hp : Measurable p)
    (w : A→ℂ) (hw : Measurable w) (F : X×Y→ℂ) (hF : Measurable F) :
    Measurable (fun x : X ↦ ∫ y,w y*F (x,p y) ∂ν) := by
  have h : Measurable (fun z : X×A ↦ w z.2*F (z.1,p z.2)) :=
    (hw.comp measurable_snd).mul (hF.comp (measurable_fst.prodMk (hp.comp measurable_snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

set_option maxHeartbeats 11000000 in
theorem tendsto_integral_crossoverSource_jointWeightedMovingError
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {μ : ℕ→ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (ν : ∀ n,Measure (Ω n)) (p : ∀ n,Ω n→Y) (hp : ∀ n,Measurable (p n))
    (w : ∀ n,Ω n→ℂ)
    {C : ℝ} (hC : 0≤C) (hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ y,‖w n y‖ ∂ν n)≤C)
    (hTight : ∀ ε>0,∃ K : Set Y,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ y in (p n) ⁻¹' Kᶜ,‖w n y‖ ∂ν n)≤ε)
    (F : ℕ→X×Y→ℂ) {B : ℝ} (hB : 0≤B) (hF : ∀ n z,‖F n z‖≤B)
    (hOn : ∀ K : Set (X×Y),IsCompact K → ∀ ε>0,
      ∀ᶠ n in atTop,∀ z∈K,‖F n z‖≤ε) :
    Tendsto (fun n ↦ ∫ x,(∫ y,w n y*F n (x,p n y) ∂ν n) ∂(μ n:Measure X)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(4*(C+1))
  let η := ε/(4*(B+1))
  let r := ε/(4*(B*C+1))
  have hδ : 0<δ := by positivity
  have hη : 0<η := by positivity
  have hr : 0<r := by positivity
  obtain ⟨K₂,hK₂,hTail₂⟩ := hTight η hη
  let U := insert μ₀ (range μ)
  have hT := isTightMeasureSet_of_isCompact_closure hμ.isCompact_insert_range.closure
  obtain ⟨K₁,hK₁,hTail₁⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT
    (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  filter_upwards [hI,hTail₂,hOn (K₁×ˢK₂) (hK₁.prod hK₂) δ hδ] with n hn hnT hnOn
  let μn := (μ n:Measure X)
  let A := (p n) ⁻¹' K₂ᶜ
  have hA : MeasurableSet A := hp n hK₂.isClosed.measurableSet.compl
  have hK₁' : MeasurableSet K₁ᶜ := hK₁.isClosed.measurableSet.compl
  have hμn : μn∈{((m : ProbabilityMeasure X):Measure X) | m∈U} :=
    ⟨μ n,mem_insert_of_mem _ (mem_range_self n),rfl⟩
  have hMT : μn.real K₁ᶜ≤r := ENNReal.toReal_le_of_le_ofReal hr.le (hTail₁ μn hμn)
  let J (x : X) := ∫ y,w n y*F n (x,p n y) ∂ν n
  have hJ (x : X) : ‖J x‖≤B*C := by
    refine (norm_integral_le_of_norm_le (hn.1.norm.const_mul B) (.of_forall fun y ↦ ?_)).trans ?_
    · change ‖w n y*F n (x,p n y)‖≤B*‖w n y‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hF n _) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hn.2 hB
  have hJK (x : X) (hx : x∈K₁) : ‖J x‖≤δ*C+B*η := by
    let g (y : Ω n) := δ*‖w n y‖+B*A.indicator (fun z ↦ ‖w n z‖) y
    have hg : Integrable g (ν n) := (hn.1.norm.const_mul δ).add ((hn.1.norm.indicator hA).const_mul B)
    refine (norm_integral_le_of_norm_le hg (.of_forall fun y ↦ ?_)).trans ?_
    · change ‖w n y*F n (x,p n y)‖≤δ*‖w n y‖+B*A.indicator (fun z ↦ ‖w n z‖) y
      rw [norm_mul]
      by_cases hy : p n y∈K₂
      · have h : y∉A := fun h ↦ h hy
        rw [Set.indicator_of_notMem h,mul_zero,add_zero,mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hnOn _ ⟨hx,hy⟩) (norm_nonneg _)
      · have h : y∈A := hy
        rw [Set.indicator_of_mem h,mul_comm B]
        exact (mul_le_mul_of_nonneg_left (hF n _) (norm_nonneg _)).trans
          (le_add_of_nonneg_left (mul_nonneg hδ.le (norm_nonneg _)))
    · unfold g
      rw [integral_add (hn.1.norm.const_mul δ) ((hn.1.norm.indicator hA).const_mul B),
        integral_const_mul,integral_const_mul,integral_indicator hA]
      exact add_le_add (mul_le_mul_of_nonneg_left hn.2 hδ.le) (mul_le_mul_of_nonneg_left hnT hB)
  let G (x : X) := δ*C+B*η+K₁ᶜ.indicator (fun _ : X ↦ B*C) x
  have hG : Integrable G μn := (integrable_const _).add ((integrable_const _).indicator hK₁')
  have hIG : (∫ x,G x ∂μn)=δ*C+B*η+(B*C)*μn.real K₁ᶜ := by
    unfold G
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hK₁'),
      integral_const,probReal_univ,one_smul,integral_indicator hK₁',integral_const,
      smul_eq_mul,Measure.real,Measure.real,Measure.restrict_apply_univ,mul_comm (B*C)]
  have hD : δ*C≤ε/4 := by
    have h := div_mul_cancel₀ ε (show (4*(C+1):ℝ)≠0 by positivity)
    change δ*(4*(C+1))=ε at h
    nlinarith only [h,mul_nonneg hδ.le (show (0:ℝ)≤4 by norm_num)]
  have hE : B*η≤ε/4 := by
    have h := div_mul_cancel₀ ε (show (4*(B+1):ℝ)≠0 by positivity)
    change η*(4*(B+1))=ε at h
    nlinarith only [h,mul_nonneg hη.le (show (0:ℝ)≤4 by norm_num)]
  have hR : B*C*r≤ε/4 := by
    have h := div_mul_cancel₀ ε (show (4*(B*C+1):ℝ)≠0 by positivity)
    change r*(4*(B*C+1))=ε at h
    nlinarith only [h,mul_nonneg hr.le (show (0:ℝ)≤4 by norm_num)]
  rw [dist_zero_right]
  calc
    ‖∫ x,J x ∂μn‖ ≤ ∫ x,G x ∂μn := by
      apply norm_integral_le_of_norm_le hG
      exact .of_forall fun x ↦ by
        by_cases hx : x∈K₁
        · have hm : x∉K₁ᶜ := fun h ↦ h hx
          simpa only [G,Set.indicator_of_notMem hm,add_zero] using hJK x hx
        · have hm : x∈K₁ᶜ := hx
          rw [show G x=δ*C+B*η+B*C by simp only [G,Set.indicator_of_mem hm]]
          exact (hJ x).trans (le_add_of_nonneg_left (by positivity))
    _ = δ*C+B*η+(B*C)*μn.real K₁ᶜ := hIG
    _ ≤ δ*C+B*η+(B*C)*r := add_le_add_right (mul_le_mul_of_nonneg_left hMT (by positivity)) _
    _ < ε := by linarith only [hD,hE,hR,hε]

set_option maxHeartbeats 12500000 in
theorem tendsto_integral_crossoverSource_jointTiltedMovingTests
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Ω₁ Ω₂ : ℕ→Type*} [∀ n,MeasurableSpace (Ω₁ n)] [∀ n,MeasurableSpace (Ω₂ n)]
    (μ : ∀ n,Measure (Ω₁ n)) (μ₀ : Measure X)
    (p : ∀ n,Ω₁ n→X) (hp : ∀ n,Measurable (p n))
    (v : ∀ n,Ω₁ n→ℝ) (hv : ∀ n,Measurable (v n)) (hv₀ : ∀ n x,0≤v n x)
    (v₀ : X→ℝ) (hvLim : Measurable v₀) (hvLim₀ : ∀ x,0≤v₀ x)
    (hV₀ : Integrable v₀ μ₀) (hPos : 0<∫ x,v₀ x ∂μ₀)
    (hV : ∀ᶠ n in atTop,Integrable (v n) (μ n) ∧ 0<∫ x,v n x ∂μ n)
    {a : ℝ} (hMass : Tendsto (fun n ↦ ∫ x,v n x ∂μ n) atTop (𝓝 (a*(∫ x,v₀ x ∂μ₀))))
    (hPosTests : ∀ g : X→ᵇℂ,Tendsto
      (fun n ↦ (∫ x,(v n x:ℂ)*g (p n x) ∂μ n)/((∫ x,v n x ∂μ n:ℝ):ℂ)) atTop
      (𝓝 ((∫ x,(v₀ x:ℂ)*g x ∂μ₀)/((∫ x,v₀ x ∂μ₀:ℝ):ℂ))))
    (ν : ∀ n,Measure (Ω₂ n)) [∀ n,SFinite (ν n)] (ν₀ : Measure Y)
    (q : ∀ n,Ω₂ n→Y) (hq : ∀ n,Measurable (q n))
    (w : ∀ n,Ω₂ n→ℂ) (hw : ∀ n,Measurable (w n))
    (w₀ : Y→ℂ) (hw₀ : Measurable w₀) (hW₀ : Integrable w₀ ν₀)
    {C : ℝ} (hC : 0≤C)
    (hW : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ y,‖w n y‖ ∂ν n)≤C)
    (hTight : ∀ ε>0,∃ K : Set Y,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ y in (q n) ⁻¹' Kᶜ,‖w n y‖ ∂ν n)≤ε)
    (hAngTests : ∀ g : Y→ᵇℂ,Tendsto (fun n ↦ ∫ y,w n y*g (q n y) ∂ν n) atTop
      (𝓝 (∫ y,w₀ y*g y ∂ν₀)))
    (f : (X×Y)→ᵇℂ) (F : ℕ→X×Y→ℂ) (hFm : ∀ n,Measurable (F n))
    {J : ℝ} (hJ : 0≤J) (hF : ∀ n z,‖F n z‖≤J)
    (hNear : ∀ K : Set (X×Y),IsCompact K → ∀ ε>0,
      ∀ᶠ n in atTop,∀ z∈K,‖F n z-f z‖≤ε) :
    Tendsto (fun n ↦ ∫ x,(v n x:ℂ)*(∫ y,w n y*F n (p n x,q n y) ∂ν n) ∂μ n) atTop
      (𝓝 ((a:ℂ)*(∫ x,(v₀ x:ℂ)*(∫ y,w₀ y*f (x,y) ∂ν₀) ∂μ₀))) := by
  obtain ⟨P,P₀,hP,_,hPLim⟩ := exists_tendsto_crossoverSourcePositive_tiltedPathLaw
    μ p hp v hv hv₀ hV μ₀ v₀ hvLim hvLim₀ hV₀ hPos hPosTests
  let E (n : ℕ) (z : X×Y) := F n z-f z
  let G n (x : X) := ∫ y,w n y*E n (x,q n y) ∂ν n
  let N n (x : X) := ∫ y,w n y*f (x,q n y) ∂ν n
  let M n (x : X) := ∫ y,w n y*F n (x,q n y) ∂ν n
  let B := J+‖f‖
  have hB : 0≤B := add_nonneg hJ (norm_nonneg _)
  have hEB (n : ℕ) (z : X×Y) : ‖E n z‖≤B :=
    (norm_sub_le _ _).trans (add_le_add (hF n z) (f.norm_coe_le_norm z))
  have hEm (n : ℕ) : Measurable (E n) := (hFm n).sub f.continuous.measurable
  have hDiff := tendsto_integral_crossoverSource_jointWeightedMovingError hPLim ν q hq w hC hW hTight
    E hB hEB hNear
  have hMC := Complex.continuous_ofReal.continuousAt.tendsto.comp hMass
  have hZero := hMC.mul hDiff
  rw [mul_zero] at hZero
  have hError : Tendsto (fun n ↦ ∫ x,(v n x:ℂ)*G n (p n x) ∂μ n) atTop (𝓝 0) := by
    apply hZero.congr'
    filter_upwards [hP,hV] with n hn hnV
    change ((∫ x,v n x ∂μ n:ℝ):ℂ)*(∫ x,G n x ∂(P n:Measure X))=_
    rw [hn (G n) (measurable_crossoverSource_movingSlice (ν n) (q n) (hq n) (w n) (hw n) (E n) (hEm n))]
    have hm : ((∫ x,v n x ∂μ n:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hnV.2.ne'
    field_simp
  have hFixed := tendsto_integral_crossoverSource_jointTiltedTests μ μ₀ p hp v hv hv₀ v₀ hvLim hvLim₀
    hV₀ hPos hV hMass hPosTests ν ν₀ q hq w hw w₀ hw₀ hW₀ hC hW hTight hAngTests f
  have h := hError.add hFixed
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hV,hW] with n hnV hnW
  have hInner (g : X×Y→ℂ) (hg : Measurable g) {V : ℝ} (hVg : ∀ z,‖g z‖≤V) (x : X) :
      Integrable (fun y ↦ w n y*g (x,q n y)) (ν n) := by
    have hPg : Measurable (fun y ↦ g (x,q n y)) := hg.comp (measurable_const.prodMk (hq n))
    apply (hnW.1.norm.mul_const V).mono' ((hw n).mul hPg).aestronglyMeasurable
    exact .of_forall fun y ↦ by
      change ‖w n y*g (x,q n y)‖≤‖w n y‖*V
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hVg _) (norm_nonneg _)
  have hOuter (g : X×Y→ℂ) (hg : Measurable g) {V : ℝ} (hVg₀ : 0≤V) (hVg : ∀ z,‖g z‖≤V) :
      Integrable (fun x ↦ (v n x:ℂ)*(∫ y,w n y*g (p n x,q n y) ∂ν n)) (μ n) := by
    have hG := (measurable_crossoverSource_movingSlice (ν n) (q n) (hq n) (w n) (hw n) g hg).comp (hp n)
    have hMeas : Measurable (fun x ↦ (v n x:ℂ)*(∫ y,w n y*g (p n x,q n y) ∂ν n)) :=
      (Complex.continuous_ofReal.measurable.comp (hv n)).mul hG
    apply (hnV.1.mul_const (V*C)).mono' hMeas.aestronglyMeasurable
    exact .of_forall fun x ↦ by
      have hN : ‖∫ y,w n y*g (p n x,q n y) ∂ν n‖≤V*C := by
        refine (norm_integral_le_of_norm_le (hnW.1.norm.const_mul V) (.of_forall fun y ↦ ?_)).trans ?_
        · rw [norm_mul,mul_comm V]
          exact mul_le_mul_of_nonneg_left (hVg _) (norm_nonneg _)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hnW.2 hVg₀
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hv₀ n x)]
      exact mul_le_mul_of_nonneg_left hN (hv₀ n x)
  have hE (x : X) : G n x=M n x-N n x := by
    unfold G E M N
    rw [← integral_sub (hInner (F n) (hFm n) (hF n) x)
      (hInner f f.continuous.measurable f.norm_coe_le_norm x)]
    exact integral_congr_ae (.of_forall fun y ↦ mul_sub ..)
  change (∫ x,(v n x:ℂ)*G n (p n x) ∂μ n)+(∫ x,(v n x:ℂ)*N n (p n x) ∂μ n)=_
  rw [← integral_add (hOuter (E n) (hEm n) hB (hEB n))
    (hOuter f f.continuous.measurable (norm_nonneg _) f.norm_coe_le_norm)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change (v n x:ℂ)*G n (p n x)+(v n x:ℂ)*N n (p n x)=(v n x:ℂ)*M n (p n x)
  rw [← mul_add,hE,sub_add_cancel]

end NHBandPoisson
