module

public import NHBandPoisson.BandPairChartDerivative

/-! Choose one two-pivot chart using only the two projective coordinates.
This choice is invariant under simultaneous translation of the roots. -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

noncomputable def bandPairPivotOrder (q : BandPairPivots G W) : ℕ :=
  (Fintype.equivFin (BandPairPivots G W) q).val

theorem bandPairPivotOrder_injective :
    Function.Injective (bandPairPivotOrder (W := W) (G := G)) :=
  fun _ _ h ↦ (Fintype.equivFin (BandPairPivots G W)).injective (Fin.ext h)

def bandPairChosenChart (q : BandPairPivots G W) : Set (BandVector W ℓ × BandVector W ℓ) :=
  {p | p∈bandPairChartDomain q ∧
    ∀ q' : BandPairPivots G W, bandPairPivotOrder q'<bandPairPivotOrder q → p∉bandPairChartDomain q'}

theorem measurableSet_bandPairChosenChart (q : BandPairPivots G W) :
    MeasurableSet (bandPairChosenChart q) := by
  classical
  have hSet : bandPairChosenChart q = bandPairChartDomain q ∩
      ⋂ q' : {q' : BandPairPivots G W // bandPairPivotOrder q'<bandPairPivotOrder q},
        (bandPairChartDomain q'.val)ᶜ := by
    ext p
    simp only [bandPairChosenChart,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,Subtype.forall]
  rw [hSet]
  exact (isOpen_bandPairChartDomain q).measurableSet.inter
    (MeasurableSet.iInter fun q' ↦ (isOpen_bandPairChartDomain q'.val).measurableSet.compl)

theorem exists_bandPairChosenChart {p : BandVector W ℓ × BandVector W ℓ}
    (h : ∃ q : BandPairPivots G W, p∈bandPairChartDomain q) :
    ∃ q : BandPairPivots G W, p∈bandPairChosenChart q := by
  let P (k : ℕ) := ∃ q : BandPairPivots G W, bandPairPivotOrder q=k ∧ p∈bandPairChartDomain q
  obtain ⟨q,hq⟩ := h
  have hEx : ∃ k, P k := ⟨bandPairPivotOrder q,⟨q,rfl,hq⟩⟩
  classical
  obtain ⟨b,hb,hD⟩ := Nat.find_spec hEx
  refine ⟨b,hD,fun c hc hC ↦ ?_⟩
  exact (Nat.find_min hEx (hb ▸ hc)) ⟨c,rfl,hC⟩

set_option maxHeartbeats 600000 in
theorem eq_of_mem_bandPairChosenChart {q q' : BandPairPivots G W}
    {p : BandVector W ℓ × BandVector W ℓ}
    (h : p∈bandPairChosenChart q) (h' : p∈bandPairChosenChart q') : q=q' := by
  rcases lt_trichotomy (bandPairPivotOrder q) (bandPairPivotOrder q') with hlt|he|hgt
  · exact (h'.2 q hlt h.1).elim
  · exact bandPairPivotOrder_injective he
  · exact (h.2 q' hgt h'.1).elim

end NHBandPoisson
