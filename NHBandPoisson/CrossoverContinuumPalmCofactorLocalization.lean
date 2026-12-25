module

public import NHBandPoisson.CrossoverContinuumPalmConditionalTail
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! Separated spatial supports give a uniformly small product of
conditional cofactor second moments. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem norm_crossoverRankOneMarkTimeIco (x : A) :
    ‖x‖=min (crossoverRankOneMarkTimeIco x:ℝ) (1-crossoverRankOneMarkTimeIco x) := by
  let t := (crossoverRankOneMarkTimeIco x:ℝ)
  have ht₀ : 0≤t := (crossoverRankOneMarkTimeIco x).property.1
  have ht₁ : t<1 := crossoverRankOneMarkTimeIco_lt_one x
  have h : (t:A)=x := crossoverRankOneMarkTimeIco_coe_circle x
  change ‖x‖=min t (1-t)
  rw [← h,UnitAddCircle.norm_eq,abs_sub_round_eq_min]
  have ht : Int.fract t=t := Int.fract_eq_self.mpr ⟨ht₀,ht₁⟩
  rw [ht]

theorem crossoverPalmDisplacementEvent_eq_norm (b : ℝ) :
    crossoverPalmDisplacementEvent b = {y : A | b≤‖y‖} := by
  ext y
  change (crossoverRankOneMarkTimeIco y:ℝ)∈Icc b (1-b) ↔ b≤‖y‖
  rw [norm_crossoverRankOneMarkTimeIco,le_min_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linarith⟩

theorem isProbabilityMeasure_crossoverContinuumPalmDisplacementLaw {T : ℝ≥0} (hT : 0<T) :
    IsProbabilityMeasure (crossoverContinuumPalmDisplacementLaw T) := by
  let : IsProbabilityMeasure (crossoverContinuumPalmSamplingLaw T) :=
    isProbabilityMeasure_crossoverContinuumPalmSamplingLaw hT
  constructor
  have h := crossoverContinuumPalmSamplingLaw_location_displacement_apply T univ univ
    MeasurableSet.univ MeasurableSet.univ
  simpa only [mem_univ,and_self,Set.ofPred_true,measure_univ,one_mul] using h.symm

def crossoverContinuumCofactorSecondMoment (T : ℝ≥0) (g : A→ℂ) (x : A) : ℝ≥0∞ :=
  ∫⁻ y,ENNReal.ofReal (‖g (x-y)‖^2) ∂crossoverContinuumPalmDisplacementLaw T

theorem crossoverContinuumCofactorSecondMoment_le_one {T : ℝ≥0} (hT : 0<T)
    {g : A→ℂ} (hg : ∀ x, ‖g x‖≤1) (x : A) :
    crossoverContinuumCofactorSecondMoment T g x≤1 := by
  let : IsProbabilityMeasure (crossoverContinuumPalmDisplacementLaw T) :=
    isProbabilityMeasure_crossoverContinuumPalmDisplacementLaw hT
  unfold crossoverContinuumCofactorSecondMoment
  calc
    _ ≤ ∫⁻ _ : A, (1:ℝ≥0∞) ∂crossoverContinuumPalmDisplacementLaw T := by
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_one.mpr (by nlinarith [hg (x-y),norm_nonneg (g (x-y))])
    _ = _ := by simp

theorem crossoverContinuumCofactorSecondMoment_le_tail {T : ℝ≥0} {g : A→ℂ}
    (hg : ∀ x, ‖g x‖≤1) {s : Set A} (hSupp : ∀ p, p∉s → g p=0)
    {x : A} {b : ℝ} (hFar : ∀ p∈s, b≤dist x p) :
    crossoverContinuumCofactorSecondMoment T g x≤
      crossoverContinuumPalmDisplacementLaw T (crossoverPalmDisplacementEvent b) := by
  let E := crossoverPalmDisplacementEvent b
  unfold crossoverContinuumCofactorSecondMoment
  rw [← lintegral_indicator_one (measurableSet_crossoverPalmDisplacementEvent b)]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (‖g (x-y)‖^2)≤E.indicator 1 y
  by_cases hy : y∈E
  · simp only [indicator_of_mem hy,Pi.one_apply]
    exact ENNReal.ofReal_le_one.mpr (by nlinarith [hg (x-y),norm_nonneg (g (x-y))])
  · have hOutside : x-y∉s := by
      intro hs
      have h := hFar (x-y) hs
      rw [dist_eq_norm,show x-(x-y)=y by abel] at h
      apply hy
      change y∈crossoverPalmDisplacementEvent b
      rwa [crossoverPalmDisplacementEvent_eq_norm]
    simp only [hSupp _ hOutside,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
      ENNReal.ofReal_zero,indicator_of_notMem hy,le_refl]

theorem exists_crossoverContinuumCofactorSecondMoment_product_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ≥0}, 2≤(T:ℝ) → ∀ {a : ℝ}, 0≤a → a≤1 →
      ∀ {s t : Set A} {g v : A→ℂ}, (∀ x, ‖g x‖≤1) → (∀ x, ‖v x‖≤1) →
      (∀ p, p∉s → g p=0) → (∀ q, q∉t → v q=0) →
      (∀ p∈s, ∀ q∈t, a≤dist p q) → ∀ x : A,
        (crossoverContinuumCofactorSecondMoment T g x)^(1/2:ℝ) *
          (crossoverContinuumCofactorSecondMoment T v x)^(1/2:ℝ) ≤
          ENNReal.ofReal (C*Real.exp (-c*(T:ℝ)*a)) := by
  obtain ⟨d,D,hd,hD,h⟩ := exists_crossoverContinuumPalmSamplingLaw_conditional_tail_le
  refine ⟨d/4,Real.sqrt D,by positivity,Real.sqrt_nonneg _,?_⟩
  intro T hT a ha ha₁ s t g v hg hv hs ht hSep x
  have hT₀ : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  let δ := crossoverPalmDisplacementEvent (a/2)
  have hδ : crossoverContinuumPalmDisplacementLaw T δ ≤ ENNReal.ofReal (D*Real.exp (-d*(T:ℝ)*(a/2))) := by
    have hProb := h hT (div_nonneg ha (by norm_num : (0:ℝ)≤2)) (by linarith : a/2≤1/2)
      (s:=univ) MeasurableSet.univ
    rw [crossoverContinuumPalmSamplingLaw_location_displacement_apply T univ δ
      MeasurableSet.univ (measurableSet_crossoverPalmDisplacementEvent _),measure_univ,one_mul,one_mul] at hProb
    exact hProb
  have hL : (∀ p∈s, a/2≤dist x p) ∨ (∀ q∈t, a/2≤dist x q) := by
    by_cases h1 : ∀ p∈s, a/2≤dist x p
    · exact Or.inl h1
    · push Not at h1
      obtain ⟨p,hp,hp'⟩ := h1
      refine Or.inr fun q hq ↦ ?_
      have hq' := (hSep p hp q hq).trans (dist_triangle p x q)
      rw [dist_comm p x] at hq'
      linarith
  have hm (e : ℝ≥0∞) (he : e≤1) : e^(1/2:ℝ)≤1 := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ)≤1/2)
  have hBound :
      (crossoverContinuumCofactorSecondMoment T g x)^(1/2:ℝ) *
        (crossoverContinuumCofactorSecondMoment T v x)^(1/2:ℝ) ≤
        (crossoverContinuumPalmDisplacementLaw T δ)^(1/2:ℝ) := by
    rcases hL with h|h
    · have hx := crossoverContinuumCofactorSecondMoment_le_tail (T:=T) hg hs h
      exact (mul_le_mul' (ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ)≤1/2))
        (hm _ (crossoverContinuumCofactorSecondMoment_le_one hT₀ hv x))).trans_eq (mul_one _)
    · have hx := crossoverContinuumCofactorSecondMoment_le_tail (T:=T) hv ht h
      exact (mul_le_mul' (hm _ (crossoverContinuumCofactorSecondMoment_le_one hT₀ hg x))
        (ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ)≤1/2))).trans_eq (one_mul _)
  refine hBound.trans ((ENNReal.rpow_le_rpow hδ (by norm_num : (0:ℝ)≤1/2)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.mul_rpow hD (by positivity),
    ← Real.sqrt_eq_rpow,← Real.exp_mul]
  congr 3
  ring

end NHBandPoisson
