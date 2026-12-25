module

public import NHBandPoisson.PoissonRatioAll
public import NHBandPoisson.PoissonDerivativeRatio

/-! The one-block form of (4.4) for all norm exponents from one half
to three halves. The zero target mass is included in the pointwise
bound, since its positive power vanishes. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCore_block_pinned_power_le (X : BandMatrix W n) (w : ℂ)
    (i : Site W n) (k : Fin n) {p : ℝ} (hp : 0 < p) :
    probeMassRatio i k (pinnedRowCandidate X w i) ^ (2*p) ≤
    Real.exp (-p * openColumnLogRatio i k w X) := by
  let v := pinnedRowCandidate X w i
  have h (j : Fin n) : 0 ≤ blockMass v j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd := div_nonneg (h k) (h i.1)
  change Real.sqrt (blockMass v k / blockMass v i.1) ^ (2*p) ≤
    Real.exp (-p * Real.log (blockMass v i.1 / blockMass v k))
  rw [Real.rpow_mul (Real.sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt hd]
  rcases hd.eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow hp.ne']
    exact Real.exp_nonneg _
  rw [Real.rpow_def_of_pos hz,← inv_div,Real.log_inv]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem revisedCore_ordinary_pinned_block_moment {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ p ∈ Icc (1/4:ℝ) (3/4),
      (∫⁻ X, ENNReal.ofReal (probeMassRatio i k (pinnedRowCandidate X w i) ^ (2*p))
        ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(openBlockDistance i.1 k:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := poisson_equation_4_4 hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W hW n hn hn' w hw i k p hp
  obtain ⟨hI,hE⟩ := (hW n hn hn' w hw i k).1 p hp
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hE)
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal
    (revisedCore_block_pinned_power_le X w i k (by linarith [hp.1] : 0 < p))

end NHBandPoisson
