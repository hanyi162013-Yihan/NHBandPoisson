module

public import PeriodicBands.ComplementaryRowMinor
public import PeriodicBands.GraphVolumeProduct
public import BernoulliLinearAlgebra.MaskCoefficient

/-! # Complementation and all-square-minor energy

Complementing both selected sets and exchanging their positions is an
involution of the finite square-minor index. Thus the unweighted sum of
complementary squared minors is exactly det(I+D*D).
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def complementSwapMinorIndex (z : BernoulliLinearAlgebra.SquareMinorIndex ι) :
    BernoulliLinearAlgebra.SquareMinorIndex ι :=
  ⟨z.2.valᶜ, Set.powersetCard.ofCard (s := z.1ᶜ) (by
    rw [Finset.card_compl, Finset.card_compl, z.2.property])⟩

theorem complementSwapMinorIndex_involutive : Function.Involutive
    (complementSwapMinorIndex (ι := ι)) := by
  intro z
  obtain ⟨I, J, hCard⟩ := z
  apply Sigma.ext (by simp [complementSwapMinorIndex])
  apply (Subtype.heq_iff_coe_eq (by intro s; simp [complementSwapMinorIndex])).mpr
  simp [complementSwapMinorIndex]

def complementaryMinorIndexEquiv : BernoulliLinearAlgebra.SquareMinorIndex ι ≃
    BernoulliLinearAlgebra.SquareMinorIndex ι :=
  ⟨complementSwapMinorIndex, complementSwapMinorIndex,
    complementSwapMinorIndex_involutive, complementSwapMinorIndex_involutive⟩

theorem complementary_row_minor_squareMinorValue (D : Matrix ι ι ℂ)
    (I : Finset ι) (J : Set.powersetCard ι I.card) :
    BernoulliLinearAlgebra.squareMinorValue D (complementSwapMinorIndex ⟨I, J⟩) =
      complementaryRowMinor D I J := by
  have hGeneral : ∀ k : ℕ, ∀ hs : Iᶜ.card = k, ∀ ht : J.valᶜ.card = k,
      BernoulliLinearAlgebra.minor k D (Set.powersetCard.ofCard hs) (Set.powersetCard.ofCard ht) =
        complementaryRowMinor D I J := by
    intro k hs ht
    have hk : k = Fintype.card ι - I.card := hs.symm.trans (Finset.card_compl I)
    subst hk
    rfl
  exact hGeneral J.valᶜ.card _ rfl

theorem complementary_minor_energy_eq_gramEnergy (D : Matrix ι ι ℂ) :
    (∑ I : Finset ι, ∑ J : Set.powersetCard ι I.card, ‖complementaryRowMinor D I J‖ ^ 2) =
      BernoulliLinearAlgebra.gramEnergy D := by
  classical
  have hSum := Equiv.sum_comp (complementaryMinorIndexEquiv (ι := ι))
    (fun z => ‖BernoulliLinearAlgebra.squareMinorValue D z‖ ^ 2)
  change (∑ z : BernoulliLinearAlgebra.SquareMinorIndex ι,
      ‖BernoulliLinearAlgebra.squareMinorValue D (complementSwapMinorIndex z)‖ ^ 2) =
    BernoulliLinearAlgebra.squareMinorEnergy D at hSum
  rw [Fintype.sum_sigma] at hSum
  simp_rw [complementary_row_minor_squareMinorValue] at hSum
  rw [hSum, ← BernoulliLinearAlgebra.allMinorEnergy_re_eq_squareMinorEnergy,
    ← BernoulliLinearAlgebra.all_minors_cauchy_binet]
  rfl

end PeriodicBands
