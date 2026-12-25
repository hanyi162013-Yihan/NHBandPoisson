module

public import NHBandPoisson.PoissonRatioTilt

/-! Recover the two deleted-row moment bounds and hence Lemma 7.1
from the tilted good-set estimates in Section 4.1. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeRatio_width {δ : ℝ} (hδ : 0<δ) (C : ℝ) :
    ∃ M : ℕ, ∀ W : ℕ,M ≤ W →
      2 ≤ W ∧ 12 ≤ δ*(W:ℝ) ∧ C * probeRatioRemainder W ≤ 1/32 := by
  obtain ⟨m,hm⟩ := exists_nat_ge (12/δ)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (eventually_probeRatioRemainder C)
  refine ⟨max 2 (max m l),fun W hW ↦ ⟨by omega,?_,hl W (by omega)⟩⟩
  rw [mul_comm]
  exact (div_le_iff₀ hδ).mp (hm.trans (Nat.cast_le.mpr (by omega)))

theorem poissonOpenRatioDecay_of_typical (h : PoissonRatioTypical) :
    PoissonOpenRatioDecay := by
  intro δ hδ hδ'
  obtain ⟨C,_,N,hN⟩ := h δ hδ hδ'
  obtain ⟨M,hM⟩ := probeRatio_width hδ C
  refine ⟨2 * Real.exp (2*C),by positivity,1/32,by norm_num,max M N,?_⟩
  intro W n hw hW hn hn' z hz i j
  obtain ⟨h₂,hwide,hε⟩ := hM W (by omega)
  obtain ⟨k,rfl⟩ : ∃ k,W = k+2 := ⟨W-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l,n = l+1 := ⟨n-1,by omega⟩
  rcases i with ⟨r,a⟩
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hg := (hN k l (by omega) hn hn' _ hq r j).1
  push_cast at hwide hε
  rw [probeTiltTest_forward hW]
  refine (probeTiltTest_mean k r j a z hδ hq hwide hg).trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  exact probeRatioGain_forward (by positivity) hδ hq (by positivity) (Or.inl rfl) hε

theorem poissonOpenLocalInverseRatio_of_typical (h : PoissonRatioTypical) :
    PoissonOpenLocalInverseRatio := by
  intro δ hδ hδ'
  obtain ⟨C,_,N,hN⟩ := h δ hδ hδ'
  obtain ⟨M,hM⟩ := probeRatio_width hδ C
  refine ⟨2 * Real.exp (2*C + 1 + 1/δ),by positivity,max M N,?_⟩
  intro W n hw hW hn hn' z hz i j hj
  obtain ⟨h₂,hwide,hε⟩ := hM W (by omega)
  obtain ⟨k,rfl⟩ : ∃ k,W = k+2 := ⟨W-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l,n = l+1 := ⟨n-1,by omega⟩
  rcases i with ⟨r,a⟩
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hg := (hN k l (by omega) hn hn' _ hq r j).2 hj
  push_cast at hwide hε
  rw [probeTiltTest_inverse hW]
  refine (probeTiltTest_mean k r j a z hδ hq hwide hg).trans (ENNReal.ofReal_le_ofReal ?_)
  exact probeRatioGain_inverse (by positivity) hδ hq (by positivity) (by exact_mod_cast hj) hε

theorem poisson_lemma7_1_of_typical (h : PoissonRatioTypical) :
    PoissonOpenDerivativeMean ∧ PoissonOpenDerivativeTail :=
  poisson_lemma7_1_of_ratios (poissonOpenRatioDecay_of_typical h)
    (poissonOpenLocalInverseRatio_of_typical h)

end NHBandPoisson

