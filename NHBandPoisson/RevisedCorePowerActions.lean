module

public import NHBandPoisson.RevisedCorePowerRegularity
public import NHBandPoisson.RevisedCoreTailPropagation

/-! Propagation with arbitrary polynomial precision. The exceptional
direction probability is charged at the chosen tolerance, independently
of the second moment on its complement. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ} {w : ℂ} {c ε B : ℝ}

def RevisedCorePowerActions (μ : Measure (BandMatrix W L)) (e : Site W n ↪ Site W L)
    (w : ℂ) (ε B : ℝ) : Prop :=
  ∀ (i : Site W n) (a k : Fin n), 0 < a.val → a.val+1 < n →
    ∀ A : BandMatrix W L → RevisedCoreMap W a k, RevisedCoreTail μ W A ε B →
      RevisedCoreUsesRows {(e (a,i.2)).1}ᶜ A →
      RevisedCoreSmall μ ε (4*B) (fun X ↦ (A X).toEuclideanLin (directionColumn e i a w X))
        (fun X ↦ ‖directionColumn e i a w X‖)

theorem DirectionLinesOn.power_actions {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    {e : Site W n ↪ Site W L} (h : DirectionLinesOn μ e w)
    (hr : ∀ r : Fin L, MeasurePreserving (directionRefresh r) (μ.prod μ) μ)
    (hW : 0 < W) (hc : 0 < c) (hc' : c ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 2)
    (hB : 1 ≤ B) (hBound : 3 * directionBound c ≤ B)
    (hReg : ∀ i : Site W n, ∀ a : Fin n, 0 < a.val → a.val+1 < n →
      μ {X | 1-c < directionEnergy w (directionColumn e i a w X)} ≤ ENNReal.ofReal (ε^3)) :
    RevisedCorePowerActions μ e w ε B := by
  intro i a k ha ha' A hT hA
  let v := directionColumn e i a w
  let F X := directionObservable w c (A X) (v X)
  let U := {X | ε^3 ≤ revisedCoreHS W (A X)}
  let S := {X | 1-c < directionEnergy w (v X)}
  let V := {X | ENNReal.ofReal (1/ε^4) ≤ F X}
  have hB' : 0 ≤ B := zero_le_one.trans hB
  have hS : μ S ≤ ENNReal.ofReal (B*ε^3) :=
    (hReg i a ha ha').trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hB))
  have hm : Measurable F := measurable_directionObservable_comp w c hT.1
    (measurable_directionColumn e i a w)
  have he : (∫⁻ X, F X ∂μ) ≤ ENNReal.ofReal B :=
    (h.integral hr hc hc' i k ha ha' A hT.1 hA).trans (ENNReal.ofReal_le_ofReal hBound)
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
      (revisedCoreDirection_large hW (A X) (v X) hε (le_of_not_ge hu) hx)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hS hT.2)) hV |>.trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson
