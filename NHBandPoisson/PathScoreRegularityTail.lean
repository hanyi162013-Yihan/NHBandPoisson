module

public import NHBandPoisson.PathScoreRegularity
public import NHBandPoisson.PathGibbsScore

/-! An exponentially small weight of irregular open-path profiles
under a Gibbs prefactor with bounded coordinate log slopes. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

def OpenPathScoreRegular {n : ℕ} (q : Fin (n+1) → ℝ) (c : ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ e, |y e|≤Real.log 20) ∧ (∀ j, c≤openPathVertexMargin q y j)

theorem exists_openPathGibbs_irregularTail_le {δ L : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hL : 0≤L) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0<c ∧ 0<η ∧ 0<W₀ ∧
      ∀ n, 2*d+2≤n → ∀ q : Fin (n+1) → ℝ, ∀ t : ℝ,
      0≤t → t≤1-δ → (∀ j, 0≤q j ∧ q j≤1-δ) →
      (∀ j, j≠Fin.last n → q j=t) → ∀ (W : ℝ), W₀≤W →
      ∀ (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ],
      ∀ H : (Fin n → ℝ) → ℝ, Measurable H →
      (∀ i x a, H x-H (openPathCoordinateShift x i a)≤L*|a|) →
      (∫⁻ x in {x | ¬OpenPathScoreRegular q c x}, openPathGibbsWeight q W H x ∂μ)≤
        n*ENNReal.ofReal (2*Real.exp (-η*W))*(∫⁻ x, openPathGibbsWeight q W H x ∂μ) := by
  obtain ⟨d,ε,c,hε,hc,hR⟩ := exists_openPath_regular_of_small_scores hδ hδ'
  let η : ℝ := ε^2/176
  let W₀ := 1+2*L/ε
  have hη : 0<η := by dsimp [η]; positivity
  have hW₀ : 0<W₀ := by dsimp [W₀]; positivity
  refine ⟨d,c,η,W₀,hc,hη,hW₀,?_⟩
  intro n hn q t ht₀ ht₁ hq hq' W hW μ hμ H hH hLip
  have hWp : 0<W := hW₀.trans_le hW
  have hDrift : L/W≤ε/2 := by
    apply (div_le_iff₀ hWp).mpr
    have hW' : 2*L/ε≤W := by unfold W₀ at hW; linarith
    have he := (div_le_iff₀ hε).mp hW'
    linarith
  have hRoot : Real.sqrt (44*(η*W)/W)=ε/2 := by
    have he : 44*(η*W)/W=(ε/2)^2 := by unfold η; field_simp [hWp.ne']; ring
    rw [he,Real.sqrt_sq (by positivity)]
  have hSet : {x | ¬OpenPathScoreRegular q c x}⊆
      {x | ∃ i, L/W+Real.sqrt (44*(η*W)/W) < |openPathEdgeScore q x i|} := by
    intro x hx
    by_contra! hnScore
    apply hx
    apply hR n hn q x t ht₀ ht₁ hq hq'
    intro e
    change ¬(∃ i, L/W+Real.sqrt (44*(η*W)/W) < |openPathEdgeScore q x i|) at hnScore
    exact (le_of_not_gt (fun h ↦ hnScore ⟨e,h⟩)).trans (by linarith [hRoot])
  refine (lintegral_mono_set hSet).trans ?_
  have hTail := openPathGibbs_anyTail_le (fun j ↦ (hq j).1)
    (fun j ↦ (hq j).2.trans (by linarith)) hWp μ hH hLip (mul_nonneg hη.le hWp.le)
  simpa only [neg_mul] using hTail

end NHBandPoisson
