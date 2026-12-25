module

public import NHBandPoisson.CrossoverArcPalmLocationMoment

/-! Two continuous location weights separate a pair of marks whose
supports have positive circular distance. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverArcPalmLocationMoment (T : ℝ≥0) (g : A→ℂ) (f : P) : ℝ≥0∞ :=
  ∫⁻ x : A,ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*
    crossoverContinuumCofactorSecondMoment T g x ∂H

theorem crossoverArcPalmLocationMoment_le_one {T : ℝ≥0} (hT : 0 < T)
    {g : A→ℂ} (hg : ∀ x,‖g x‖≤1) {f : P} (hf : ∀ t,f t≤1) :
    crossoverArcPalmLocationMoment T g f≤1 := by
  refine (lintegral_mono (g:=fun _ ↦ (1:ℝ≥0∞)) ?_).trans_eq (by simp)
  intro x
  exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (hf _))
    (crossoverContinuumCofactorSecondMoment_le_one hT hg x)).trans_eq (one_mul _)

theorem crossoverArcPalmLocationMoment_le_tail {T : ℝ≥0} {g : A→ℂ}
    (hg : ∀ x,‖g x‖≤1) {s : Set A} (hSupp : ∀ x ∉ s,g x=0) {a : ℝ} {f : P}
    (hf : ∀ t,f t≤1) (hFar : ∀ x : A,0<f (crossoverRankOneMarkTimeIco x) → ∀ y ∈ s,a≤dist x y) :
    crossoverArcPalmLocationMoment T g f≤
      crossoverContinuumPalmDisplacementLaw T (crossoverPalmDisplacementEvent a) := by
  let c := crossoverContinuumPalmDisplacementLaw T (crossoverPalmDisplacementEvent a)
  refine (lintegral_mono (g:=fun _ ↦ c) ?_).trans_eq (by simp [c])
  intro x
  change ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*crossoverContinuumCofactorSecondMoment T g x≤c
  by_cases hx : 0 < f (crossoverRankOneMarkTimeIco x)
  · exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (hf _))
      (crossoverContinuumCofactorSecondMoment_le_tail (T:=T) hg hSupp (hFar x hx))).trans_eq (one_mul _)
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx),zero_mul]
    exact zero_le

theorem exists_crossoverArcPalmLocationTest_separated
    {s t : Set A} (hs : s.Nonempty) {a : ℝ} (ha : 0 < a)
    (hSep : ∀ p ∈ s,∀ q ∈ t,a≤dist p q) :
    ∃ f : P, (∀ u,0≤f u) ∧ (∀ u,f u≤1) ∧
      (∀ x : A,0<f (crossoverRankOneMarkTimeIco x) → ∀ p ∈ s,a/3≤dist x p) ∧
      (∀ x : A,0<(1-f) (crossoverRankOneMarkTimeIco x) → ∀ q ∈ t,a/3≤dist x q) := by
  let f (x : A) := min 1 (max 0 ((infDist x s-a/3)/(a/3)))
  have hInf : Continuous (fun x : A ↦ infDist x s-a/3) :=
    (continuous_infDist_pt (s:=s)).sub continuous_const
  have hc : Continuous f := continuous_const.min (continuous_const.max (hInf.div_const _))
  let F : P := ⟨fun u ↦ f ((u:ℝ):A),
    hc.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)⟩
  have hF (x : A) : F (crossoverRankOneMarkTimeIco x)=f x := by
    change f (((crossoverRankOneMarkTimeIco x):ℝ):A)=f x
    rw [crossoverRankOneMarkTimeIco_coe_circle]
  refine ⟨F,fun _ ↦ le_min zero_le_one (le_max_left _ _),fun _ ↦ min_le_left _ _,?_,?_⟩
  · intro x hx p hp
    rw [hF] at hx
    have h₀ : 0 < (infDist x s-a/3)/(a/3) := by
      unfold f at hx
      exact (lt_max_iff.mp (hx.trans_le (min_le_right _ _))).resolve_left (lt_irrefl _)
    have hd : a/3 ≤ infDist x s := by
      have hn := (lt_div_iff₀ (by positivity : 0<a/3)).mp h₀
      linarith
    exact hd.trans (infDist_le_dist_of_mem hp)
  · intro x hx q hq
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,hF,sub_pos] at hx
    have h₁ : (infDist x s-a/3)/(a/3)<1 := by
      unfold f at hx
      exact (le_max_right _ _).trans_lt ((min_lt_iff.mp hx).resolve_left (lt_irrefl _))
    have h₂ : infDist x s<2*a/3 := by
      have hn := (div_lt_iff₀ (by positivity : 0<a/3)).mp h₁
      linarith
    obtain ⟨p,hp,hd⟩ := (infDist_lt_iff hs).mp h₂
    have ht := (hSep p hp q hq).trans (dist_triangle p x q)
    rw [dist_comm p x] at ht
    linarith

theorem exists_crossoverArcPalmLocationMoment_product_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ≥0}, 2≤(T:ℝ) →
      ∀ {a : ℝ}, 0 < a → a≤1 → ∀ {s t : Set A}, s.Nonempty →
      ∀ {g b : A→ℂ}, (∀ x,‖g x‖≤1) → (∀ x,‖b x‖≤1) →
        (∀ p ∉ s,g p=0) → (∀ p ∉ t,b p=0) → (∀ p ∈ s,∀ q ∈ t,a≤dist p q) →
        ∃ f : P, (∀ u,0≤f u) ∧ (∀ u,f u≤1) ∧
          (crossoverArcPalmLocationMoment T g f)^(1/2:ℝ)*
            (crossoverArcPalmLocationMoment T b f)^(1/2:ℝ)+
          (crossoverArcPalmLocationMoment T g (1-f))^(1/2:ℝ)*
            (crossoverArcPalmLocationMoment T b (1-f))^(1/2:ℝ)≤
          ENNReal.ofReal (C*Real.exp (-c*(T:ℝ)*a)) := by
  obtain ⟨c,C,hc,hC,hTail⟩ := exists_crossoverContinuumPalmSamplingLaw_conditional_tail_le
  refine ⟨c/6,2*Real.sqrt C,by positivity,by positivity,?_⟩
  intro T hT a ha ha₁ s t hs g b hg hb hSuppg hSuppb hSep
  obtain ⟨f,hf,hf₁,hFarG,hFarB⟩ := exists_crossoverArcPalmLocationTest_separated hs ha hSep
  refine ⟨f,hf,hf₁,?_⟩
  have hT₀ : 0 < T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  let V := crossoverContinuumPalmDisplacementLaw T (crossoverPalmDisplacementEvent (a/3))
  have hV : V≤ENNReal.ofReal (C*Real.exp (-c*(T:ℝ)*(a/3))) := by
    have h := hTail hT (by positivity : 0≤a/3) (by linarith : a/3≤1/2) (s:=univ) MeasurableSet.univ
    rw [crossoverContinuumPalmSamplingLaw_location_displacement_apply T univ _
      MeasurableSet.univ (measurableSet_crossoverPalmDisplacementEvent _),measure_univ,one_mul,one_mul] at h
    exact h
  have hf' (x : unitInterval) : (1-f) x≤1 := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,sub_le_self_iff]
    exact hf x
  have hg₁ := crossoverArcPalmLocationMoment_le_tail (T:=T) hg hSuppg hf₁ hFarG
  have hb₁ := crossoverArcPalmLocationMoment_le_tail (T:=T) hb hSuppb hf' hFarB
  have hG := crossoverArcPalmLocationMoment_le_one hT₀ hg hf'
  have hB := crossoverArcPalmLocationMoment_le_one hT₀ hb hf₁
  have hroot {x y : ℝ≥0∞} (h : x≤y) : x^(1/2:ℝ)≤y^(1/2:ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
  have h₁ := (mul_le_mul' (hroot hg₁) (hroot hB)).trans_eq (by rw [ENNReal.one_rpow,mul_one])
  have h₂ := (mul_le_mul' (hroot hG) (hroot hb₁)).trans_eq (by rw [ENNReal.one_rpow,one_mul])
  refine (add_le_add h₁ h₂).trans ((add_le_add (hroot hV) (hroot hV)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),Real.mul_rpow hC (by positivity),
    ← Real.sqrt_eq_rpow,← Real.exp_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [show -c*(T:ℝ)*(a/3)*(1/2:ℝ)=-(c/6)*(T:ℝ)*a by ring]
  ring

end NHBandPoisson
