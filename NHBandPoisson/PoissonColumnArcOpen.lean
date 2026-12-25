module

public import NHBandPoisson.PoissonColumnArc

/-! Section 6.2, Step 3. The ambient observation can be any measurable
window with the stated conditional line law after refreshing the chosen
block. On an open path this includes both physical endpoints. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ} {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
variable {a : Fin L} {k : Fin n}

theorem poisson_arc_observable (w : ℂ) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hr : MeasurePreserving (directionRefresh a) (μ.prod μ) μ)
    (v : BandMatrix W L → DirectionWindow W k) (hv : Measurable v)
    (hline : ∀ᵐ X ∂μ, DirectionLineLaw μ (fun Y ↦ v (directionRefresh a (X,Y))) w)
    {I : Type} [Fintype I] (A : BandMatrix W L → Matrix I (RevisedCoreIndex W k) ℂ)
    (hm : Measurable A) (hA : RevisedCoreUsesRows {a}ᶜ A) :
    (∫⁻ X, directionObservable w c (A X) (v X) ∂μ) ≤ ENNReal.ofReal (3 * directionBound c) := by
  let F X := directionObservable w c (A X) (v X)
  have hF : Measurable F := measurable_directionObservable_comp w c hm hv
  rw [← hr.lintegral_comp hF,lintegral_prod (fun t ↦ F (directionRefresh a t))
    (hF.comp hr.measurable).aemeasurable]
  refine le_trans (b := ∫⁻ _ : BandMatrix W L, ENNReal.ofReal (3 * directionBound c) ∂μ)
    (lintegral_mono_ae ?_) (by simp)
  filter_upwards [hline] with X hX
  simp only [F,hA.refresh]
  exact hX.bound (A X) hc hc'

/-- The output space of the map is arbitrary. Only the input window
needs a conditional line law, with its own block indexing. -/
theorem poisson_arc_action (hw : 0 < W) (w : ℂ) {c ε B : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 2)
    (hB : 1 ≤ B) (hbound : 3 * directionBound c ≤ B)
    (hr : MeasurePreserving (directionRefresh a) (μ.prod μ) μ)
    (v : BandMatrix W L → DirectionWindow W k) (hv : Measurable v)
    (hline : ∀ᵐ X ∂μ, DirectionLineLaw μ (fun Y ↦ v (directionRefresh a (X,Y))) w)
    (hreg : μ {X | 1-c < directionEnergy w (v X)} ≤ ENNReal.ofReal (ε^3))
    {I : Type} [Fintype I] (A : BandMatrix W L → Matrix I (RevisedCoreIndex W k) ℂ)
    (hT : RevisedCoreTail μ W A ε B) (hA : RevisedCoreUsesRows {a}ᶜ A) :
    RevisedCoreSmall μ ε (4*B) (fun X ↦ (A X).toEuclideanLin (v X)) (fun X ↦ ‖v X‖) := by
  let F X := directionObservable w c (A X) (v X)
  let U := {X | ε^3 ≤ revisedCoreHS W (A X)}
  let S := {X | 1-c < directionEnergy w (v X)}
  let V := {X | ENNReal.ofReal (1/ε^4) ≤ F X}
  have hB' : 0 ≤ B := zero_le_one.trans hB
  have hS : μ S ≤ ENNReal.ofReal (B*ε^3) :=
    hreg.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hB))
  have hm : Measurable F := measurable_directionObservable_comp w c hT.1 hv
  have he : (∫⁻ X, F X ∂μ) ≤ ENNReal.ofReal B :=
    (poisson_arc_observable w hc hc' hr v hv hline A hT.1 hA).trans
      (ENNReal.ofReal_le_ofReal hbound)
  have hV : μ V ≤ ENNReal.ofReal (2*B*ε^3) := by
    refine (revisedCore_markov μ F hm.aemeasurable
      (by positivity : 0 < 1/ε^4) he).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = B*ε^3*ε := by field_simp
      _ ≤ B*ε^3*2 := by gcongr
      _ = _ := by ring
  have hSub : {X | ε * ‖v X‖ < ‖(A X).toEuclideanLin (v X)‖} ⊆ S ∪ U ∪ V := by
    intro X hx
    by_cases hs : X ∈ S
    · exact Or.inl (Or.inl hs)
    by_cases hu : X ∈ U
    · exact Or.inl (Or.inr hu)
    right
    change ENNReal.ofReal (1/ε^4) ≤ directionObservable w c (A X) (v X)
    rw [directionObservable,ite_eq_left (show directionEnergy w (v X) ≤ 1-c from le_of_not_gt hs)]
    exact ENNReal.ofReal_le_ofReal
      (revisedCoreDirection_large hw (A X) (v X) hε (le_of_not_ge hu) hx)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hS hT.2)) hV |>.trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem poisson_arc_actions_open (hw : 0 < W) (w : ℂ) {c ε B : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 2)
    (hB : 1 ≤ B) (hbound : 3 * directionBound c ≤ B)
    (hreg : ∀ i : Site W L, ∀ a : Fin L, openMatrixLaw W L
      {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤ ENNReal.ofReal (ε^3)) :
    PoissonArcActions (openMatrixLaw W L) OpenAdjacent w ε B := by
  intro i r I _ A hT hA
  exact poisson_arc_action hw w hc hc' hε hε' hB hbound (directionRefresh_openMatrixLaw r)
    (revisedCoreOpenWindow i r w) (measurable_directionColumn (Function.Embedding.refl _) i r w)
    (directionLine_open hw i r w) (hreg i r) A hT hA

end NHBandPoisson
