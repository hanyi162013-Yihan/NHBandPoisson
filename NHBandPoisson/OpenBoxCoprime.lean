module

public import NHBandPoisson.OpenPathMinorWitness
public import NHBandPoisson.NonzeroCoordinates

/-! Almost sure disjointness of the spectrum and each principal-minor
spectrum for the open Gaussian box. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

theorem ae_openCharpoly_coprime_principalMinors {W ℓ : ℕ} (hW : 0<W) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly :=
  ae_charpoly_coprime_principalMinors_of_witness hW (measurableEmbedding_assembleOpen W ℓ)
    (symbolicOpenMatrix W ℓ) symbolicOpenMatrix_map_eval exists_openBox_charpoly_coprime_principalMinor

end NHBandPoisson
