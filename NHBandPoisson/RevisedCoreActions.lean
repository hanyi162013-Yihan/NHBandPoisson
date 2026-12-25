module

public import NHBandPoisson.RevisedCoreMarkov
public import NHBandPoisson.RevisedCoreEquations

/-! Pass from the bounds for the individual actions to the two-end
formula. The estimate for a difference uses the same operators on the
two graphs and allows the exceptional sets of all four terms to differ. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]

def RevisedCoreSmall (μ : Measure Ω) (ε B : ℝ) (x : Ω → E) (a : Ω → ℝ) : Prop :=
  μ {t | ε * a t < ‖x t‖} ≤ ENNReal.ofReal (B * ε^3)

variable {μ : Measure Ω} {ν : Measure Ω'} {ε B C : ℝ}
    {x y z : Ω → E} {a b : Ω → ℝ}

theorem RevisedCoreSmall.comp (h : RevisedCoreSmall μ ε B x a) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) : RevisedCoreSmall ν ε B (x ∘ f) (a ∘ f) := by
  have hpre := Measure.le_map_apply (μ := ν) hf.measurable.aemeasurable {t | ε * a t < ‖x t‖}
  rw [hf.map_eq] at hpre
  exact hpre.trans h

theorem RevisedCoreSmall.pair (hε : 0 < ε) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : RevisedCoreSmall μ ε B x a) (hy : RevisedCoreSmall μ ε C y b)
    (h : ∀ᵐ t ∂μ, ‖z t‖ ≤ ‖x t‖ + ‖y t‖) :
    RevisedCoreSmall μ ε (B+C) z (fun t ↦ a t + b t) := by
  let S := {t | ε * a t < ‖x t‖}
  let T := {t | ε * b t < ‖y t‖}
  have hSub : {t | ε * (a t + b t) < ‖z t‖} ≤ᵐ[μ] S ∪ T := by
    filter_upwards [h] with t ht
    intro hd
    change ε * (a t + b t) < ‖z t‖ at hd
    by_cases hs : ε * a t < ‖x t‖
    · exact Or.inl hs
    · exact Or.inr (show ε * b t < ‖y t‖ by linarith)
  refine (measure_mono_ae hSub).trans ((measure_union_le _ _).trans ((add_le_add hx hy).trans_eq ?_))
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]

theorem RevisedCoreSmall.normalized (hx : RevisedCoreSmall μ ε B x a)
    {s : ℝ} (hs : 0 ≤ s) {f g : Ω → ℝ}
    (hf : ∀ᵐ t ∂μ, f t = ‖x t‖ / s) (hg : ∀ t, g t = a t / s)
    (hε : 0 < ε) (hBC : B ≤ C) :
    μ {t | ε * g t < f t} ≤ ENNReal.ofReal (C * ε^3) := by
  refine le_trans (b := μ {t | ε * a t < ‖x t‖}) (measure_mono_ae ?_)
    (hx.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  filter_upwards [hf] with t ht
  intro h
  change ε * g t < f t at h
  rw [ht,hg,← mul_div_assoc] at h
  exact lt_of_not_ge fun h' ↦ h.not_ge (div_le_div_of_nonneg_right h' hs)

variable {W L n : ℕ} {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq J] [DecidableEq K]

theorem revisedCore_action_small (hW : 0 < W) (A : Ω → Matrix I J ℂ)
    (v : Ω → EuclideanSpace ℂ J) (hB : 0 ≤ B) (hε : 0 < ε)
    (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (he : RevisedCoreEvaluation μ W A ε B)
    (hd : RevisedCoreClippedDirection μ W A v B) :
    RevisedCoreSmall μ ε (4*B) (fun t ↦ (A t).toEuclideanLin (v t)) (fun t ↦ ‖v t‖) :=
  revisedCore_action_tail μ hW A v hB hε hε' hScale he hd

omit [DecidableEq J] in
theorem RevisedCoreEvaluation.comp {A : Ω → Matrix I J ℂ}
    (h : RevisedCoreEvaluation μ W A ε B) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) :
    RevisedCoreEvaluation ν W (A ∘ f) ε B := by
  have hm : Measurable (fun t ↦ ENNReal.ofReal (revisedCoreHS W (A t))) :=
    ((measurable_matrixSquareMass.comp h.1).sqrt.div_const _).ennreal_ofReal
  exact ⟨h.1.comp hf.measurable,(hf.lintegral_comp hm).trans_le h.2⟩

theorem revisedCore_difference_small (hε : 0 < ε) (hB : 0 ≤ B)
    (A : Ω → Matrix I J ℂ) (D : Ω → Matrix I K ℂ)
    (p q : Ω → EuclideanSpace ℂ J) (r s : Ω → EuclideanSpace ℂ K)
    (v : Ω → EuclideanSpace ℂ I)
    (hp : RevisedCoreSmall μ ε (4*B) (fun t ↦ (A t).toEuclideanLin (p t)) (fun t ↦ ‖p t‖))
    (hq : RevisedCoreSmall μ ε (4*B) (fun t ↦ (A t).toEuclideanLin (q t)) (fun t ↦ ‖q t‖))
    (hr : RevisedCoreSmall μ ε (4*B) (fun t ↦ (D t).toEuclideanLin (r t)) (fun t ↦ ‖r t‖))
    (hs : RevisedCoreSmall μ ε (4*B) (fun t ↦ (D t).toEuclideanLin (s t)) (fun t ↦ ‖s t‖))
    (h : ∀ᵐ t ∂μ, v t = (A t).toEuclideanLin (p t-q t) + (D t).toEuclideanLin (r t-s t)) :
    RevisedCoreSmall μ ε (4*B+4*B+(4*B+4*B)) v (fun t ↦ ‖p t‖+‖q t‖+(‖r t‖+‖s t‖)) := by
  have hA := RevisedCoreSmall.pair (z := fun t ↦ (A t).toEuclideanLin (p t-q t))
    hε (by positivity) (by positivity) hp hq (Eventually.of_forall fun t ↦
      by rw [map_sub]; exact norm_sub_le _ _)
  have hD := RevisedCoreSmall.pair (z := fun t ↦ (D t).toEuclideanLin (r t-s t))
    hε (by positivity) (by positivity) hr hs (Eventually.of_forall fun t ↦
      by rw [map_sub]; exact norm_sub_le _ _)
  refine RevisedCoreSmall.pair hε (by positivity) (by positivity) hA hD ?_
  filter_upwards [h] with t ht
  rw [ht]
  exact norm_add_le _ _

end NHBandPoisson
