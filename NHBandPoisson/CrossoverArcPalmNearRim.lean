module

public import NHBandPoisson.CrossoverArcPalmSeparation

/-! Localization of a mixed Palm cofactor moment when one mark is
supported on the two short rims of an arc. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)
local notation "P" => C(unitInterval,ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "H" => (AddCircle.haarAddCircle : Measure A)

theorem crossoverArcPalmLocationMoment_le_two_closedBalls
    {T : ℝ≥0} (hT : 0<T) {g : A→ℂ} (hg : ∀ x,‖g x‖≤1) {f : P}
    (hf₁ : ∀ t,f t≤1) (p q : A) {R : ℝ} (hR : 0≤R)
    (hNear : ∀ x : A,0<f (crossoverRankOneMarkTimeIco x) →
      x∈closedBall p R ∪ closedBall q R) :
    crossoverArcPalmLocationMoment T g f≤ENNReal.ofReal (4*R) := by
  let S := closedBall p R ∪ closedBall q R
  have hVol : H = (volume:Measure A) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  have hBall (x : A) : H (closedBall x R)≤ENNReal.ofReal (2*R) := by
    rw [hVol,AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc
    _ ≤ ∫⁻ x : A,S.indicator (fun _ ↦ (1:ℝ≥0∞)) x ∂H := by
      apply lintegral_mono
      intro x
      by_cases hx : x∈S
      · rw [indicator_of_mem hx]
        exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (hf₁ _))
          (crossoverContinuumCofactorSecondMoment_le_one hT hg x)).trans_eq (one_mul _)
      · change ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*_≤_
        rw [indicator_of_notMem hx,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt (fun ht ↦ hx (hNear x ht))),
          zero_mul]
    _ = H S := by rw [lintegral_indicator (measurableSet_closedBall.union measurableSet_closedBall)]; simp [S]
    _ ≤ H (closedBall p R)+H (closedBall q R) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (4*R) := by
      refine (add_le_add (hBall p) (hBall q)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf

theorem exists_crossoverArcPalmLocationMoment_product_rim_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ≥0}, 2≤(T:ℝ) →
      ∀ {r : ℝ}, 0<r → r≤1/2 → ∀ (p q : A) {g b : A→ℂ},
        (∀ x,‖g x‖≤1) → (∀ x,‖b x‖≤1) →
        (∀ x∉closedBall p (2*r) ∪ closedBall q (2*r),b x=0) →
        ∃ f : P, (∀ t,0≤f t) ∧ (∀ t,f t≤1) ∧
          (crossoverArcPalmLocationMoment T g f)^(1/2:ℝ)*
            (crossoverArcPalmLocationMoment T b f)^(1/2:ℝ)+
          (crossoverArcPalmLocationMoment T g (1-f))^(1/2:ℝ)*
            (crossoverArcPalmLocationMoment T b (1-f))^(1/2:ℝ)≤
          ENNReal.ofReal (16*r+C*Real.exp (-c*(T:ℝ)*r)) := by
  obtain ⟨c,C,hc,hC,hTail⟩ := exists_crossoverContinuumPalmSamplingLaw_conditional_tail_le
  refine ⟨c/2,Real.sqrt C,by positivity,Real.sqrt_nonneg _,?_⟩
  intro T hT r hr hr₁ p q g b hg hb hSupp
  have hT₀ : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  let d (x : A) := min (dist x p) (dist x q)
  let F (x : A) := min 1 (max 0 ((4*r-d x)/r))
  have hD : Continuous d := (continuous_id.dist continuous_const).min (continuous_id.dist continuous_const)
  have hF : Continuous F := continuous_const.min
    (continuous_const.max ((continuous_const.sub hD).div_const _))
  let f : P := ⟨fun u ↦ F ((u:ℝ):A),hF.comp ((AddCircle.continuous_mk' _).comp continuous_subtype_val)⟩
  have hf (t : unitInterval) : 0≤f t := le_min zero_le_one (le_max_left _ _)
  have hf₁ (t : unitInterval) : f t≤1 := min_le_left _ _
  have hAt (x : A) : f (crossoverRankOneMarkTimeIco x)=F x := by
    change F (((crossoverRankOneMarkTimeIco x):ℝ):A)=F x
    rw [crossoverRankOneMarkTimeIco_coe_circle]
  have hNear (x : A) (hx : 0<f (crossoverRankOneMarkTimeIco x)) :
      x∈closedBall p (4*r) ∪ closedBall q (4*r) := by
    rw [hAt] at hx
    have hDiv : 0<(4*r-d x)/r := (lt_max_iff.mp (hx.trans_le (min_le_right _ _))).resolve_left (lt_irrefl _)
    have hD' : d x<4*r := by linarith only [(lt_div_iff₀ hr).mp hDiv]
    unfold d at hD'
    exact (min_lt_iff.mp hD').imp (fun h ↦ mem_closedBall.mpr h.le) (fun h ↦ mem_closedBall.mpr h.le)
  have hFar (x : A) (hx : 0<(1-f) (crossoverRankOneMarkTimeIco x)) :
      ∀ y∈closedBall p (2*r) ∪ closedBall q (2*r),r≤dist x y := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,sub_pos,hAt] at hx
    have hDiv : (4*r-d x)/r<1 :=
      (le_max_right _ _).trans_lt ((min_lt_iff.mp hx).resolve_left (lt_irrefl _))
    have hD' : 3*r<d x := by linarith only [(div_lt_iff₀ hr).mp hDiv]
    intro y hy
    rcases hy with hy|hy
    · have hP := (hD'.trans_le (min_le_left (dist x p) (dist x q))).le
      linarith only [hP,dist_triangle x y p,mem_closedBall.mp hy]
    · have hQ := (hD'.trans_le (min_le_right (dist x p) (dist x q))).le
      linarith only [hQ,dist_triangle x y q,mem_closedBall.mp hy]
  have hF₁ (t : unitInterval) : (1-f) t≤1 := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,sub_le_self_iff]
    exact hf t
  have hGNear := crossoverArcPalmLocationMoment_le_two_closedBalls hT₀ hg hf₁ p q (by positivity) hNear
  have hBNear := crossoverArcPalmLocationMoment_le_two_closedBalls hT₀ hb hf₁ p q (by positivity) hNear
  have hGFar := crossoverArcPalmLocationMoment_le_one hT₀ hg hF₁
  have hBFar := crossoverArcPalmLocationMoment_le_tail (T:=T) hb hSupp hF₁ hFar
  have hTailR : crossoverContinuumPalmDisplacementLaw T (crossoverPalmDisplacementEvent r)≤
      ENNReal.ofReal (C*Real.exp (-c*(T:ℝ)*r)) := by
    have h := hTail hT hr.le hr₁ (s:=univ) MeasurableSet.univ
    rw [crossoverContinuumPalmSamplingLaw_location_displacement_apply T univ _
      MeasurableSet.univ (measurableSet_crossoverPalmDisplacementEvent _),measure_univ,one_mul,one_mul] at h
    exact h
  refine ⟨f,hf,hf₁,?_⟩
  have hNearB := mul_le_mul' (ENNReal.rpow_le_rpow hGNear (by norm_num : (0:ℝ)≤1/2))
    (ENNReal.rpow_le_rpow hBNear (by norm_num : (0:ℝ)≤1/2))
  have hFarB := mul_le_mul' (ENNReal.rpow_le_rpow hGFar (by norm_num : (0:ℝ)≤1/2))
    (ENNReal.rpow_le_rpow (hBFar.trans hTailR) (by norm_num : (0:ℝ)≤1/2))
  refine (add_le_add hNearB hFarB).trans_eq ?_
  rw [ENNReal.one_rpow,one_mul,← sq,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,ENNReal.rpow_one]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/2),
    ← Real.sqrt_eq_rpow,Real.sqrt_mul hC,← Real.exp_half,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring_nf

end NHBandPoisson
