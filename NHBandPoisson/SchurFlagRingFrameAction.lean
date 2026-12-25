module

public import NHBandPoisson.RingAmplitudeShares
public import NHBandPoisson.SchurFlagFrameAction

/-! The ring covariance is the average of the three adjacent frame masses. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

theorem schurFlagRingRawBlockCovariance_eq_adjacent_sum
    (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) (i : Fin L) :
    schurFlagRingRawBlockCovariance d V i =
      ∑ j : Fin L, if Adjacent i j then schurFlagRingBlockMass d V j else 0 := by
  let e := schurFlagRingActiveEmbedding d i
  let P (j : Fin L) := (flagActiveRows (schurFlagRingBlockEmbedding d j))ᴴ *
    flagActiveRows (schurFlagRingBlockEmbedding d j)
  have hActive (r : R) : r ∈ range e ↔ Adjacent i (d r).1 := by
    constructor
    · rintro ⟨s,rfl⟩
      change Adjacent i (d (d.symm s.val)).1
      simpa only [d.apply_symm_apply] using s.property
    · intro h
      exact ⟨⟨d r,h⟩,d.symm_apply_apply r⟩
  have hBlock (j : Fin L) (r : R) :
      r ∈ range (schurFlagRingBlockEmbedding d j) ↔ (d r).1 = j := by
    constructor
    · rintro ⟨s,rfl⟩
      change (d (d.symm (j,s))).1 = j
      rw [d.apply_symm_apply]
    · intro h
      refine ⟨(d r).2,d.injective ?_⟩
      change d (d.symm (j,(d r).2)) = d r
      rw [d.apply_symm_apply,← h,Prod.eta]
  have hProj : (flagActiveRows e)ᴴ * flagActiveRows e =
      ∑ j, if Adjacent i j then P j else 0 := by
    ext r s
    simp only [Matrix.sum_apply,Matrix.ite_apply,P,conjTranspose_mul_flagActiveRows]
    by_cases h : r = s
    · subst s
      simp only [Matrix.diagonal_apply_eq,hActive,hBlock]
      rw [Finset.sum_eq_single (d r).1]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · simp [h]
  change Vᴴ * ((flagActiveRows e)ᴴ * flagActiveRows e) * V = _
  rw [hProj,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Adjacent i j <;> simp [h,P,schurFlagRingBlockMass,flagConstraintCovariance]

theorem schurFlagRingBlockCovariance_eq_threePointAverage (hL : 3 ≤ L)
    (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ) (i : Fin L) :
    schurFlagRingBlockCovariance d V i =
      frameMassThreePointAverage (finRotate L) (schurFlagRingBlockMass d V) i := by
  rw [schurFlagRingBlockCovariance,schurFlagRingRawBlockCovariance_eq_adjacent_sum,
    sum_if_adjacent_eq_neighbors hL,Fin.sum_univ_three,frameMassThreePointAverage]
  simp [cycleNeighbor,add_assoc]

theorem schurFlagRingFrameAction_nonneg (hL : 3 ≤ L)
    (d : R ≃ Site W L) (V : Matrix R (Fin k) ℂ)
    (hT : ∀ i, (schurFlagRingBlockMass d V i).PosDef) :
    0 ≤ schurFlagRingFrameAction d V := by
  unfold schurFlagRingFrameAction
  simp_rw [schurFlagRingBlockCovariance_eq_threePointAverage hL]
  exact frameMassAction_threePoint_nonneg (finRotate L) (schurFlagRingBlockMass d V) hT

end NHBandPoisson
