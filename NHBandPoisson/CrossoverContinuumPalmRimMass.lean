module

public import NHBandPoisson.CrossoverContinuumPalmCofactorLocalization
public import NHBandPoisson.CrossoverRankOnePalmTailIntegral

/-! The square-root conditional cofactor mass of an arc costs its
length plus an inverse crossover-time boundary contribution. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverContinuumPalmArc (p : A) (d : ℝ) : Set A :=
  (fun x : ℝ ↦ p+(x:A)) '' Icc 0 d

theorem measurableSet_crossoverContinuumPalmArc (p : A) (d : ℝ) :
    MeasurableSet (crossoverContinuumPalmArc p d) :=
  (isCompact_Icc.image (continuous_const.add (AddCircle.continuous_mk' (1:ℝ)))).isClosed.measurableSet

def crossoverContinuumPalmRimMass (T : ℝ≥0) (e : Set A) (x : A) : ℝ :=
  Real.sqrt ((crossoverContinuumCofactorSecondMoment T (e.indicator (1:A→ℂ)) x).toReal)

theorem measurable_crossoverContinuumPalmRimMass (T : ℝ≥0) {e : Set A} (he : MeasurableSet e) :
    Measurable (crossoverContinuumPalmRimMass T e) := by
  let f := e.indicator (1:A→ℂ)
  have hf : Measurable f := measurable_const.indicator he
  let ν := crossoverContinuumPalmDisplacementLaw T
  let : SFinite ν := by
    unfold ν crossoverContinuumPalmDisplacementLaw crossoverRankOneRelativeMarkLaw
    infer_instance
  have hF : Measurable (fun p : A×A ↦ ENNReal.ofReal (‖f (p.1-p.2)‖^2)) :=
    (((hf.comp (measurable_fst.sub measurable_snd)).norm.pow_const (2:ℕ)).ennreal_ofReal)
  exact Real.continuous_sqrt.measurable.comp (hF.lintegral_prod_right' (ν:=ν)).ennreal_toReal

private theorem norm_crossoverRimIndicator_le_one (e : Set A) (x : A) :
    ‖e.indicator (1:A→ℂ) x‖≤1 := by
  by_cases hx : x∈e <;> simp [hx]

theorem crossoverContinuumPalmRimMass_nonneg_le_one {T : ℝ≥0} (hT : 0<T) (e : Set A) (x : A) :
    0≤crossoverContinuumPalmRimMass T e x ∧ crossoverContinuumPalmRimMass T e x≤1 := by
  have h := crossoverContinuumCofactorSecondMoment_le_one hT (norm_crossoverRimIndicator_le_one e) x
  exact ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h⟩)⟩

private theorem distance_crossoverContinuumPalmArc_zero_lower {d x : ℝ}
    (hx : x∈Icc d 1) {y : A} (hy : y∈crossoverContinuumPalmArc 0 d) :
    min (x-d) (1-x)≤dist (x:A) y := by
  rcases hy with ⟨z,hz,rfl⟩
  change min (x-d) (1-x)≤dist (x:A) (0+(z:A))
  rw [zero_add,dist_eq_norm,← AddCircle.coe_sub]
  have ht₀ : 0≤x-z := sub_nonneg.mpr (hz.2.trans hx.1)
  have ht₁ : x-z≤1 := (sub_le_self _ hz.1).trans hx.2
  have hNorm : ‖((x-z:ℝ):A)‖=min (x-z) (1-(x-z)) := by
    rcases lt_or_eq_of_le ht₁ with hlt|he
    · rw [norm_crossoverRankOneMarkTimeIco,crossoverRankOneMarkTimeIco_coe_of_mem_Ico ⟨ht₀,hlt⟩]
    · rw [he,AddCircle.coe_period,norm_zero,sub_self,min_eq_right zero_le_one]
  rw [hNorm]
  exact le_min ((min_le_left _ _).trans (sub_le_sub_left hz.2 x))
    ((min_le_right _ _).trans (by linarith [hz.1]))

private theorem integral_crossoverContinuumPalmRim_exp_le {a d : ℝ} (ha : 0<a) (hd : d≤1) :
    (∫ x in Icc d 1, Real.exp (-a*min (x-d) (1-x))) ≤ 2/a := by
  let f (x : ℝ) := Real.exp (-a*min (x-d) (1-x))
  have he : (∫ x in Icc d 1,f x)=∫ y in Icc (0:ℝ) (1-d), Real.exp (-a*min y (1-d-y)) := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hd,← intervalIntegral.integral_of_le (sub_nonneg.mpr hd)]
    have h := intervalIntegral.integral_comp_add_right (f:=f) (a:=0) (b:=1-d) d
    rw [zero_add,sub_add_cancel] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro y _
    unfold f
    dsimp only
    rw [add_sub_cancel_right,show 1-(y+d)=1-d-y by ring]
  change (∫ x in Icc d 1,f x)≤_
  rw [he]
  have h := integral_crossoverIntervalExponential_tail_le (b:=0) (w:=1-d) ha
  simpa only [sub_zero,mul_zero,Real.exp_zero,mul_one] using h

theorem exists_integral_crossoverContinuumPalmRimMass_le :
    ∃ C : ℝ, 0≤C ∧ ∀ {T : ℝ≥0}, 2≤(T:ℝ) → ∀ {d : ℝ}, 0≤d → d≤1 → ∀ p : A,
      (∫ x : A,crossoverContinuumPalmRimMass T (crossoverContinuumPalmArc p d) x ∂H) ≤
      d+C/(T:ℝ) := by
  obtain ⟨c,D,hc,hD,hTail⟩ := exists_crossoverContinuumPalmSamplingLaw_conditional_tail_le
  refine ⟨4*Real.sqrt D/c,by positivity,?_⟩
  intro T hT d hd hd₁ p
  have hT₀ : 0<(T:ℝ) := by linarith
  have hT' : 0<T := by exact_mod_cast hT₀
  let e := crossoverContinuumPalmArc 0 d
  let F := crossoverContinuumPalmRimMass T e
  have hRot (x : A) : crossoverContinuumPalmRimMass T (crossoverContinuumPalmArc p d) (p+x)=F x := by
    unfold F crossoverContinuumPalmRimMass crossoverContinuumCofactorSecondMoment
    congr 2
    apply lintegral_congr
    intro y
    have he : p+x-y∈crossoverContinuumPalmArc p d↔x-y∈e := by
      unfold e crossoverContinuumPalmArc
      constructor
      · rintro ⟨z,hz,hz'⟩
        refine ⟨z,hz,?_⟩
        change p+(z:A)=p+x-y at hz'
        change 0+(z:A)=x-y
        rw [zero_add]
        exact add_left_cancel (hz'.trans (add_sub_assoc p x y))
      · rintro ⟨z,hz,hz'⟩
        refine ⟨z,hz,?_⟩
        change 0+(z:A)=x-y at hz'
        change p+(z:A)=p+x-y
        rw [zero_add] at hz'
        rw [hz',add_sub_assoc]
    by_cases h : x-y∈e
    · simp only [indicator_of_mem h,indicator_of_mem (he.mpr h),Pi.one_apply]
    · simp only [indicator_of_notMem h,indicator_of_notMem (fun h' ↦ h (he.mp h'))]
  rw [← integral_add_left_eq_self (μ:=H)
    (f:=crossoverContinuumPalmRimMass T (crossoverContinuumPalmArc p d)) p]
  simp_rw [hRot]
  rw [AddCircle.integral_haarAddCircle,inv_one,one_smul,← AddCircle.integral_preimage (1:ℝ) 0,
    zero_add,← integral_Icc_eq_integral_Ioc]
  let U (x : ℝ) := F (x:A)
  have hU : Measurable U := (measurable_crossoverContinuumPalmRimMass T
    (measurableSet_crossoverContinuumPalmArc 0 d)).comp (AddCircle.continuous_mk' (1:ℝ)).measurable
  have hUbd (x : ℝ) := crossoverContinuumPalmRimMass_nonneg_le_one hT' e (x:A)
  have hInt (a b : ℝ) : IntegrableOn U (Icc a b) :=
    (integrableOn_const measure_Icc_lt_top.ne (C:=(1:ℝ))).mono'
      hU.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        exact (Real.norm_of_nonneg (hUbd x).1).trans_le (hUbd x).2)
  have hLeft : (∫ x in Icc (0:ℝ) d,U x)≤d := by
    have h := setIntegral_mono_on (hInt 0 d) (integrableOn_const measure_Icc_lt_top.ne)
      measurableSet_Icc (fun x _ ↦ (hUbd x).2)
    rwa [setIntegral_const,measureReal_def,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal hd,smul_eq_mul,mul_one] at h
  let a := c*(T:ℝ)/2
  have ha : 0<a := by dsimp [a]; positivity
  have hRight : (∫ x in Icc d 1,U x) ≤ Real.sqrt D*(2/a) := by
    let V (x : ℝ) := Real.sqrt D*Real.exp (-a*min (x-d) (1-x))
    have hV : Continuous V := by unfold V; fun_prop
    refine (setIntegral_mono_on (hInt d 1) (hV.continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc ?_).trans ?_
    · intro x hx
      let r := min (x-d) (1-x)
      have hr₀ : 0≤r := le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
      have hr₁ : r≤1/2 := by
        dsimp [r]
        linarith [min_le_left (x-d) (1-x),min_le_right (x-d) (1-x)]
      have h := hTail hT hr₀ hr₁ (s:=univ) MeasurableSet.univ
      rw [crossoverContinuumPalmSamplingLaw_location_displacement_apply T univ _
        MeasurableSet.univ (measurableSet_crossoverPalmDisplacementEvent _),measure_univ,one_mul,one_mul] at h
      have hLat := crossoverContinuumCofactorSecondMoment_le_tail (T:=T)
        (norm_crossoverRimIndicator_le_one e) (fun _ hp ↦ indicator_of_notMem hp _)
        (fun _ hy ↦ distance_crossoverContinuumPalmArc_zero_lower hx hy)
      have hAll := Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLat.trans h))
      rw [ENNReal.toReal_ofReal (by positivity),Real.sqrt_mul hD,Real.sqrt_eq_rpow (Real.exp _),
        ← Real.exp_mul] at hAll
      change U x ≤ V x
      have hExp : (-c*(T:ℝ)*r)*(1/2:ℝ)= -a*r := by dsimp [a]; ring
      rw [hExp] at hAll
      exact hAll
    · unfold V
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_crossoverContinuumPalmRim_exp_le ha hd₁) (Real.sqrt_nonneg _)
  have hAdd : (∫ x in Icc (0:ℝ) d,U x)+(∫ x in Icc d 1,U x)=∫ x in Icc (0:ℝ) 1,U x := by
    have hIn (a b : ℝ) (hab : a≤b) : IntervalIntegrable U volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hInt a b
    simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hd,
      ← intervalIntegral.integral_of_le hd₁,← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_add_adjacent_intervals (hIn 0 d hd) (hIn d 1 hd₁)
  change (∫ x in Icc (0:ℝ) 1,U x)≤_
  rw [← hAdd]
  refine (add_le_add hLeft hRight).trans_eq ?_
  dsimp [a]
  congr 1
  field_simp
  ring

theorem crossoverContinuumCofactorSecondMoment_indicator (T : ℝ≥0) {e : Set A}
    (he : MeasurableSet e) (x : A) :
    crossoverContinuumCofactorSecondMoment T (e.indicator (1:A→ℂ)) x =
      crossoverContinuumPalmDisplacementLaw T {y | x-y∈e} := by
  let D : Set A := {y | x-y∈e}
  have hD : MeasurableSet D := (measurable_const.sub measurable_id) he
  unfold crossoverContinuumCofactorSecondMoment
  rw [← lintegral_indicator_one hD]
  apply lintegral_congr
  intro y
  by_cases hy : x-y∈e
  · have h : y∈D := hy
    simp only [indicator_of_mem hy,indicator_of_mem h,Pi.one_apply,norm_one,one_pow,ENNReal.ofReal_one]
  · have h : y∉D := hy
    simp only [indicator_of_notMem hy,indicator_of_notMem h,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
      ENNReal.ofReal_zero]

theorem crossoverContinuumPalmRimMass_union_le {T : ℝ≥0} (hT : 0<T) {e f : Set A}
    (he : MeasurableSet e) (hf : MeasurableSet f) (x : A) :
    crossoverContinuumPalmRimMass T (e∪f) x≤
      crossoverContinuumPalmRimMass T e x+crossoverContinuumPalmRimMass T f x := by
  let μ := crossoverContinuumPalmDisplacementLaw T
  let : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverContinuumPalmDisplacementLaw hT
  let E : Set A := {y | x-y∈e}
  let F : Set A := {y | x-y∈f}
  have hEq : {y : A | x-y∈e∪f}=E∪F := rfl
  unfold crossoverContinuumPalmRimMass
  rw [crossoverContinuumCofactorSecondMoment_indicator T (he.union hf),
    crossoverContinuumCofactorSecondMoment_indicator T he,
    crossoverContinuumCofactorSecondMoment_indicator T hf,hEq]
  change Real.sqrt (μ (E∪F)).toReal ≤ Real.sqrt (μ E).toReal + Real.sqrt (μ F).toReal
  have h := measureReal_union_le (μ:=μ) E F
  refine (Real.sqrt_le_sqrt h).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change (μ E).toReal+(μ F).toReal≤_
  nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a:=μ E)),
    Real.sq_sqrt (ENNReal.toReal_nonneg (a:=μ F)),
    mul_nonneg (Real.sqrt_nonneg (μ E).toReal) (Real.sqrt_nonneg (μ F).toReal)]

theorem exists_integral_crossoverContinuumPalmRimMass_two_arcs_le :
    ∃ C : ℝ, 0≤C ∧ ∀ {T : ℝ≥0}, 2≤(T:ℝ) → ∀ {d e : ℝ}, 0≤d → d≤1 → 0≤e → e≤1 →
      ∀ p q : A, (∫ x : A,crossoverContinuumPalmRimMass T
        (crossoverContinuumPalmArc p d ∪ crossoverContinuumPalmArc q e) x ∂H) ≤
        d+e+C/(T:ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_integral_crossoverContinuumPalmRimMass_le
  refine ⟨2*C,by positivity,?_⟩
  intro T hT d e hd hd₁ he he₁ p q
  have hT₀ : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  let A₀ := crossoverContinuumPalmArc p d
  let A₁ := crossoverContinuumPalmArc q e
  have h₀ : MeasurableSet A₀ := measurableSet_crossoverContinuumPalmArc _ _
  have h₁ : MeasurableSet A₁ := measurableSet_crossoverContinuumPalmArc _ _
  have hInt {S : Set A} (hS : MeasurableSet S) : Integrable (crossoverContinuumPalmRimMass T S) H :=
    (integrable_const (μ:=H) (1:ℝ)).mono'
      (measurable_crossoverContinuumPalmRimMass T hS).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (crossoverContinuumPalmRimMass_nonneg_le_one hT₀ S x).1).trans_le
        (crossoverContinuumPalmRimMass_nonneg_le_one hT₀ S x).2)
  calc
    _ ≤ ∫ x : A,crossoverContinuumPalmRimMass T A₀ x+crossoverContinuumPalmRimMass T A₁ x ∂H :=
      integral_mono (hInt (h₀.union h₁)) ((hInt h₀).add (hInt h₁))
        (crossoverContinuumPalmRimMass_union_le hT₀ h₀ h₁)
    _ = (∫ x : A,crossoverContinuumPalmRimMass T A₀ x ∂H)+
        (∫ x : A,crossoverContinuumPalmRimMass T A₁ x ∂H) := integral_add (hInt h₀) (hInt h₁)
    _ ≤ _ := (add_le_add (h hT hd hd₁ p) (h hT he he₁ q)).trans_eq (by ring)

end NHBandPoisson
