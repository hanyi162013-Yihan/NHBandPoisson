module

public import NHBandPoisson.CrossoverCirclePalmTail
public import NHBandPoisson.CrossoverPalmMarkConcentration

/-! Integrating over both winding marks gives exponential separation
between the omitted block and the location sampled from the Palm profile. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local notation "Z" => P × (A × A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem measurable_crossoverCirclePalmDensity (T : ℝ) :
    Measurable (fun z : Z×A ↦ crossoverCirclePalmDensity T z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let m := crossoverRankOneMarkTimeIco
  have hm := measurable_crossoverRankOneMarkTimeIco
  have he : Measurable (fun p : P × unitInterval ↦ p.1 p.2) := continuous_eval.measurable
  have h₁ : Measurable (fun z : Z×A ↦ z.1.1 (m z.2)) :=
    he.comp ((measurable_fst.comp measurable_fst).prodMk (hm.comp measurable_snd))
  have h₂ : Measurable (fun z : Z×A ↦ crossoverBridgeDrift T (m z.1.2.1) (m z.1.2.2)) :=
    (continuous_crossoverBridgeDrift T).measurable.comp
      ((hm.comp measurable_fst.snd.fst).prodMk (hm.comp measurable_fst.snd.snd))
  unfold crossoverCirclePalmDensity
  exact Real.continuous_exp.measurable.comp (h₁.add
    (he.comp (h₂.prodMk (hm.comp measurable_snd))))

theorem measurable_crossoverCirclePalmTail (T b : ℝ) :
    Measurable (fun z : Z ↦ crossoverCirclePalmTail T b z.1 z.2.1 z.2.2) := by
  let G (z : Z×A) := crossoverCirclePalmDensity T z.1.1 z.1.2.1 z.1.2.2 z.2
  let E : Set (Z×A) :=
    {z | (crossoverRankOneMarkTimeIco (z.2-z.1.2.1):ℝ)∈Icc b (1-b)}
  have hG : Measurable G := measurable_crossoverCirclePalmDensity T
  have hE : MeasurableSet E := (measurable_subtype_coe.comp
    (measurable_crossoverRankOneMarkTimeIco.comp (measurable_snd.sub measurable_fst.snd.fst)))
      measurableSet_Icc
  have hM := ((hG.indicator hE).stronglyMeasurable.integral_prod_right' (ν:=H)).measurable.div
    (hG.stronglyMeasurable.integral_prod_right' (ν:=H)).measurable
  convert hM using 1
  funext z
  unfold crossoverCirclePalmTail
  rw [Pi.div_apply]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change (if (z,x)∈E then G (z,x) else 0)=E.indicator G (z,x)
  rw [Set.indicator]
  by_cases h : (z,x)∈E <;> simp only [h,ite_true,ite_false]

theorem crossoverCirclePalmTail_nonneg_le_one (T b : ℝ) (f : P) (p q : A) :
    0≤crossoverCirclePalmTail T b f p q ∧ crossoverCirclePalmTail T b f p q≤1 := by
  let U := f+crossoverBridgeDrift T (crossoverRankOneMarkTimeIco p) (crossoverRankOneMarkTimeIco q)
  let D := crossoverCirclePalmDensity T f p q
  let E : Set A := {x | (crossoverRankOneMarkTimeIco (x-p):ℝ)∈Icc b (1-b)}
  have hE : MeasurableSet E := (measurable_subtype_coe.comp
    (measurable_crossoverRankOneMarkTimeIco.comp (measurable_id.sub_const p))) measurableSet_Icc
  have hD : Measurable D := (measurable_crossoverCirclePalmDensity T).comp
    ((measurable_const (a:=(f,(p,q)))).prodMk measurable_id)
  have hD₀ (x : A) : 0<D x := Real.exp_pos _
  have hI : Integrable D H := (integrable_const (μ:=H) (Real.exp ‖U‖)).mono'
    hD.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hD₀ x).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm U _)))
  have hSupp : Function.support D=univ := by
    ext x
    simp [Function.mem_support,(hD₀ x).ne']
  have hPos : 0<∫ x,D x ∂H := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hD₀ x).le) hI,hSupp,measure_univ]
    exact zero_lt_one
  have hNun (x : A) : 0≤E.indicator D x := by
    by_cases hx : x∈E <;> simp [hx,(hD₀ x).le]
  have hLe (x : A) : E.indicator D x≤D x := by
    by_cases hx : x∈E <;> simp [hx,(hD₀ x).le]
  have hTail : crossoverCirclePalmTail T b f p q=((∫ x,E.indicator D x ∂H)/(∫ x,D x ∂H)) := by
    unfold crossoverCirclePalmTail
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    change (if x∈E then D x else 0)=E.indicator D x
    rw [Set.indicator]
    by_cases hx : x∈E <;> simp only [hx,ite_true,ite_false]
  rw [hTail]
  exact ⟨div_nonneg (integral_nonneg hNun) hPos.le,
    (div_le_one hPos).2 (integral_mono (hI.indicator hE) hI hLe)⟩

theorem exists_integral_crossoverCirclePalmTail_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ≥0}, 2≤(T:ℝ) → ∀ {b : ℝ}, 0≤b → b≤1/2 →
      (∫ z : Z,crossoverCirclePalmTail T b z.1 z.2.1 z.2.2
        ∂((crossoverBrownianBridgePathLaw T:Measure P).prod (crossoverRankOneMarkLaw T))) ≤
        C*Real.exp (-c*(T:ℝ)*b) := by
  obtain ⟨d,D,hd,hD,hMid⟩ := exists_integral_crossoverCirclePalmTail_middle_le
  let c := min d (1/64)
  have hc : 0<c := lt_min hd (by norm_num)
  refine ⟨c,D+2176,hc,by positivity,?_⟩
  intro T hT b hb hb₁
  let μ := (crossoverBrownianBridgePathLaw T:Measure P)
  let ν := crossoverRankOneMarkLaw T
  have hT₀ : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  let : IsProbabilityMeasure ν := isProbabilityMeasure_crossoverRankOneMarkLaw hT₀
  let F (z : Z) := crossoverCirclePalmTail T b z.1 z.2.1 z.2.2
  let R := D*Real.exp (-d*(T:ℝ)*b)
  have hR : 0≤R := by unfold R; positivity
  have hBd (z : Z) := crossoverCirclePalmTail_nonneg_le_one T b z.1 z.2.1 z.2.2
  have hF : Integrable F (μ.prod ν) := (integrable_const (μ:=μ.prod ν) (1:ℝ)).mono'
    (measurable_crossoverCirclePalmTail T b).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hBd z).1]
      exact (hBd z).2)
  have hBound (p : A×A) : (∫ f : P,F (f,p) ∂μ) ≤ R+crossoverPalmMarkBad.indicator (1:A×A→ℝ) p := by
    by_cases hp : p∈crossoverPalmMarkBad
    · have hh : (∫ f : P,F (f,p) ∂μ) ≤ 1 := by
        have hI : Integrable (fun f : P ↦ F (f,p)) μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
          ((measurable_crossoverCirclePalmTail T b).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg (hBd (f,p)).1]; exact (hBd (f,p)).2)
        simpa [μ] using integral_mono hI (integrable_const (1:ℝ)) (fun f ↦ (hBd (f,p)).2)
      simp only [indicator_of_mem hp,Pi.one_apply]
      linarith
    · have hGood : (crossoverRankOneMarkTimeIco (p.2-p.1):ℝ)∈Icc (1/4) (3/4) := by
        simpa [crossoverPalmMarkBad] using hp
      rw [indicator_of_notMem hp,add_zero]
      exact hMid hT hb p.1 p.2 hGood.1 hGood.2
  have hI : Integrable (crossoverPalmMarkBad.indicator (1:A×A→ℝ)) ν :=
    (integrable_const (μ:=ν) (1:ℝ)).indicator measurableSet_crossoverPalmMarkBad
  rw [integral_prod_symm F hF]
  calc
    _ ≤ ∫ p : A×A,R+crossoverPalmMarkBad.indicator (1:A×A→ℝ) p ∂ν :=
      integral_mono hF.integral_prod_right ((integrable_const _).add hI) hBound
    _ = R+ν.real crossoverPalmMarkBad := by
      rw [integral_add (integrable_const (μ:=ν) R) hI,integral_indicator_one measurableSet_crossoverPalmMarkBad]
      simp
    _ ≤ _ := by
      have h₁ : Real.exp (-d*(T:ℝ)*b)≤Real.exp (-c*(T:ℝ)*b) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left d (1/64))) T.coe_nonneg) hb
      have h₂ : Real.exp (-(T:ℝ)/128)≤Real.exp (-c*(T:ℝ)*b) := by
        apply Real.exp_le_exp.mpr
        have hReg : c*b≤1/128 := by
          have hle := mul_le_mul (min_le_right d (1/64)) hb₁ hb (by norm_num : (0:ℝ)≤1/64)
          norm_num at hle
          exact hle
        nlinarith [mul_le_mul_of_nonneg_right hReg T.coe_nonneg]
      have h := (measureReal_crossoverPalmMarkBad_le hT).trans
        (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤2176))
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hD) h

end NHBandPoisson
