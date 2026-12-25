module

public import NHBandPoisson.PoissonDirectionReverse

/-! Open-path part of (6.5) with probability at most 2/W⁴ for every source
and every block. Reflection permits the source to approach either endpoint. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem direction_open_regularity : DirectionOpenRegularity := by
  intro δ hδ hδ'
  obtain ⟨d,c,hc,h⟩ := direction_marginal_rate hδ hδ'.le
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  refine ⟨c,hc,2,by norm_num,K+2*d+3,?_⟩
  intro W n hW _ hn hn' w hw
  obtain ⟨k,rfl⟩ : ∃ k,W=k+2 := ⟨W-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have hm : (m:ℝ) ≤ ((k:ℝ)+2)^2 := by exact_mod_cast (show m ≤ (k+2)^2 by omega)
  have hk : K ≤ k := by omega
  have hs (i : Site (k+2) (m+1)) (a : Fin (m+1)) (hi : i.1.val + d ≤ m) :
      openMatrixLaw (k+2) (m+1) {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤
        ENNReal.ofReal (2/((k+2:ℕ):ℝ)^4) := by
    obtain ⟨hwide,ht⟩ := hK k hk i.1 hi hm w hw
    rw [show ((k+2:ℕ):ℝ) = (k:ℝ)+2 by push_cast; rfl]
    exact (directionWindow_bad_le k w i a c hδ ⟨sq_nonneg _,hw⟩ hwide).trans ht
  intro i a
  by_cases hi : i.1.val+d ≤ m
  · exact hs i a hi
  · rw [directionReverse_event]
    apply hs
    simp only [Fin.val_rev]
    omega

theorem revisedCoreDirection_of_ring_regularity (hr : DirectionRingRegularity) :
    RevisedCoreDirectionEstimate :=
  revisedCoreDirection_of_regularity (direction_regularity_of_parts direction_open_regularity hr)

end NHBandPoisson

