module

public import NHBandPoisson.RevisedCoreOpenEvaluation

/-! Exponential decay of the evaluation operators on a single open
interval. The target window has radius one, so at most one step is
lost from the distance to its center. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W n r : ℕ}

def RevisedCoreEndDecay : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n r : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ hn : 2 ≤ n, 2 ≤ r →
    ∀ w ∈ bulk δ, ∀ k : Fin n, r ≤ k.val → k.val+r < n → ∀ b : Fin 2,
      RevisedCoreEvaluation (openMatrixLaw W n) W (revisedCoreEndMap hn k w b)
        (revisedCoreTolerance W r d) B

theorem revisedCore_end_exp (hW : 0 < W) (hr : 2 ≤ r) {c : ℝ} (hc : 0 < c) :
    Real.exp (-(c/W)*((r-1:ℕ):ℝ)) ≤ revisedCoreTolerance W r (c/12) ^ 6 := by
  unfold revisedCoreTolerance
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
    (le_add_of_nonneg_right (by positivity)) _)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hl : (r:ℝ) ≤ 2*((r-1:ℕ):ℝ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
  have hw : 0 < (W:ℝ) := by positivity
  field_simp
  norm_num
  linarith

theorem revisedCoreEndDecay_of_endpoint (h : RevisedCoreEndpointColumn) :
    RevisedCoreEndDecay := by
  intro δ hδ hδ'
  obtain ⟨C,hC,c,hc,M,hM⟩ := h δ hδ hδ'
  refine ⟨c/12,by positivity,256*C,by positivity,M,?_⟩
  intro W n r hw hW hn hn' h₂ hr w hw' k hk hk' b
  refine ⟨measurable_revisedCoreEndMap W h₂ k w b,?_⟩
  let D := C * Real.exp (-(c/W)*((r-1:ℕ):ℝ))
  have he (i : Site W 2) : (∫⁻ X, revisedCoreEndNorm h₂ k w i X ∂openMatrixLaw W n) ≤
      ENNReal.ofReal D := by
    let x := revisedCoreEnds W h₂ i
    have hx : revisedCoreEnd x.1 := revisedCoreEndBlock_end h₂ i.1
    apply hM W n hw hW hn hn' w hw' x hx k (r-1)
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    unfold OpenAdjacent at ha'
    unfold openBlockDistance
    unfold revisedCoreEnd at hx
    omega
  refine (revisedCoreEndMap_mean_le hW h₂ k w b he).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold D
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (revisedCore_end_exp hW hr hc) (by positivity)

end NHBandPoisson
