module

public import NHBandPoisson.RevisedCoreTailDecay

/-! Step 3 uses only one tail of the evaluation operator. Both the
existing first moment and the new conditional probability estimate
give this tail. It passes to restrictions and pullbacks without loss. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {I I' J J' Ω Ω' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {W : ℕ} {ε B C : ℝ} {A : Ω → Matrix I J ℂ}

theorem RevisedCoreEvaluation.tail (h : RevisedCoreEvaluation μ W A ε B) (hε : 0 < ε) :
    RevisedCoreTail μ W A ε B := by
  have hm : Measurable fun X ↦ ENNReal.ofReal (revisedCoreHS W (A X)) :=
    ((measurable_matrixSquareMass.comp h.1).sqrt.div_const _).ennreal_ofReal
  refine ⟨h.1,le_trans (measure_mono ?_) ((revisedCore_markov μ _ hm.aemeasurable
    (by positivity : 0 < ε^3) h.2).trans_eq ?_)⟩
  · exact fun _ hx ↦ ENNReal.ofReal_le_ofReal hx
  · congr 1
    field_simp

theorem RevisedCoreTail.mono (h : RevisedCoreTail μ W A ε B) (hε : 0 < ε) (hBC : B ≤ C) :
    RevisedCoreTail μ W A ε C :=
  ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

theorem RevisedCoreTail.comp (h : RevisedCoreTail μ W A ε B) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) :
    RevisedCoreTail ν W (A ∘ f) ε B := by
  have hpre := Measure.le_map_apply (μ:=ν) hf.measurable.aemeasurable
    {t | ε^3 ≤ revisedCoreHS W (A t)}
  rw [hf.map_eq] at hpre
  exact ⟨h.1.comp hf.measurable,hpre.trans h.2⟩

theorem RevisedCoreTail.pad [DecidableEq J'] (h : RevisedCoreTail μ W A ε B)
    (r : I' ↪ I) (c : J ↪ J') :
    RevisedCoreTail μ W (fun X ↦ revisedCorePad r c (A X)) ε B := by
  have hm : Measurable (fun X ↦ (A X).submatrix r id) :=
    Measurable.of_eval_matrix _ fun i j ↦ h.1.eval_matrix (i:=r i) (j:=j)
  refine ⟨measurable_matrixMul_complex hm measurable_const,le_trans (measure_mono ?_) h.2⟩
  exact fun x hx ↦ le_trans hx (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (revisedCorePad_mass r c (A x))) (Real.sqrt_nonneg _))

theorem revisedCore_tail_action [DecidableEq J] (hW : 0 < W) (A : Ω → Matrix I J ℂ)
    (v : Ω → EuclideanSpace ℂ J) (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2)
    (hScale : 1/(W:ℝ) ≤ ε) (he : RevisedCoreTail μ W A ε B)
    (hd : RevisedCoreClippedDirection μ W A v B) :
    RevisedCoreSmall μ ε (4*B) (fun t ↦ (A t).toEuclideanLin (v t)) (fun t ↦ ‖v t‖) := by
  let g t := ENNReal.ofReal (revisedCoreDirection W (A t) (v t))
  obtain ⟨S,hS,hm,hg⟩ := hd
  let U := {t | ε^3 ≤ revisedCoreHS W (A t)}
  let V := {t | ENNReal.ofReal (1/ε^4) ≤ Sᶜ.indicator g t}
  have hV : μ V ≤ ENNReal.ofReal (2*B*ε^3) := by
    refine (revisedCore_markov μ (Sᶜ.indicator g) hm
      (by positivity : 0 < 1/ε^4) hg).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = B*ε^3*ε := by field_simp
      _ ≤ B*ε^3*2 := by gcongr
      _ = _ := by ring
  have hS' : μ S ≤ ENNReal.ofReal (B*ε^3) := by
    refine hS.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show B/(W:ℝ)^3 = B*(1/(W:ℝ))^3 by ring]
    gcongr
  have hSub : {t | ε * ‖v t‖ < ‖(A t).toEuclideanLin (v t)‖} ⊆ S ∪ U ∪ V := by
    intro t ht
    by_cases hs : t ∈ S
    · exact Or.inl (Or.inl hs)
    by_cases hu : t ∈ U
    · exact Or.inl (Or.inr hu)
    right
    change ENNReal.ofReal (1/ε^4) ≤ Sᶜ.indicator g t
    rw [Set.indicator_of_mem (show t ∈ Sᶜ from hs)]
    exact ENNReal.ofReal_le_ofReal
      (revisedCoreDirection_large hW (A t) (v t) hε (le_of_not_ge hu) ht)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hS' he.2)) hV |>.trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson
