module

public import NHBandPoisson.GaussianDeterminantChannelReindex

/-! Rank-one Gaussian determinant duality, with arbitrary finite site and channel indices. -/

@[expose] public noncomputable section

open Matrix ExteriorAlgebra MeasureTheory Module
open scoped NNReal BigOperators

namespace NHBandPoisson

variable {S I J K L : Type*} [Fintype S] [Fintype I] [Fintype J] [Fintype K] [Fintype L] {m : ℕ}
local notation "V" => Fin m → ℂ
local notation "M" => Matrix (Fin m) (Fin m) ℂ

def gaussianPrimalFirstChannel (a : S → K → I → V) (b : S → J → K → V) (p : S × (I × J)) : M :=
  ∑ k, vecMulVec (a p.1 k p.2.1) (b p.1 p.2.2 k)

def gaussianPrimalSecondChannel (c : S → L → J → V) (d : S → I → L → V) (p : S × (I × J)) : M :=
  ∑ l, vecMulVec (c p.1 l p.2.2) (d p.1 p.2.1 l)

def gaussianDualFirstChannel (a : S → K → I → V) (d : S → I → L → V) (p : S × (K × L)) : M :=
  ∑ i, vecMulVec (a p.1 p.2.1 i) (d p.1 i p.2.2)

def gaussianDualSecondChannel (c : S → L → J → V) (b : S → J → K → V) (p : S × (K × L)) : M :=
  -(∑ j, vecMulVec (c p.1 p.2.2 j) (b p.1 j p.2.1))

theorem gaussianRankOneDeterminantContractions_eq
    (σ : S → ℝ≥0) (a : S → K → I → V) (b : S → J → K → V)
    (c : S → L → J → V) (d : S → I → L → V) :
    gaussianDeterminantContraction (fun p : S × (I × J) ↦ σ p.1)
      (gaussianPrimalFirstChannel a b) (gaussianPrimalSecondChannel c d) =
    gaussianDeterminantContraction (fun p : S × (K × L) ↦ σ p.1)
      (gaussianDualFirstChannel a d) (gaussianDualSecondChannel c b) := by
  let Φ := exteriorDeterminantMatrixAction m
  let b₀ := Pi.basisFun ℂ (Fin (m+m))
  let X (u : V) := ∑ i, u i • b₀ (Fin.castAdd m i)
  let Y (v : V) := ∑ i, v i • b₀ (Fin.natAdd m i)
  have hRank (u v : V) : Φ (vecMulVec u v) = ι ℂ (X u)*ι ℂ (Y v) :=
    exteriorBilinearActionLinear_vecMulVec _ _ u v
  have h (s : S) :
      (∑ i : I, ∑ j : J, Φ (gaussianPrimalFirstChannel a b (s,(i,j))) *
        Φ (gaussianPrimalSecondChannel c d (s,(i,j)))) =
      ∑ k : K, ∑ l : L, Φ (gaussianDualFirstChannel a d (s,(k,l))) *
        Φ (gaussianDualSecondChannel c b (s,(k,l))) := by
    unfold gaussianPrimalFirstChannel gaussianPrimalSecondChannel gaussianDualFirstChannel gaussianDualSecondChannel
    simp only [map_sum,map_neg,hRank,mul_neg,Finset.sum_neg_distrib]
    exact exteriorGaussian_quarticChannel_eq (fun k i ↦ X (a s k i)) (fun j k ↦ Y (b s j k))
      (fun l j ↦ X (c s l j)) (fun i l ↦ Y (d s i l))
  unfold gaussianDeterminantContraction
  simp only [Fintype.sum_prod_type,← Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (fun v : ExteriorAlgebra ℂ (ExteriorDeterminantVariables m) ↦ (2*(σ s:ℝ):ℂ) • v) (h s)

/-- The determinant duality for spatial rank-one noise and its flavor channels. -/
theorem integral_gaussianRankOneDeterminantDuality
    (D : M) (σ : S → ℝ≥0) (a : S → K → I → V) (b : S → J → K → V)
    (c : S → L → J → V) (d : S → I → L → V) :
    (∫ z, (gaussianAffineMatrix D (gaussianPrimalFirstChannel a b)
        (gaussianPrimalSecondChannel c d) z).det
        ∂Measure.pi (fun p : S × (I × J) ↦ circularGaussian (σ p.1))) =
      ∫ z, (gaussianAffineMatrix D (gaussianDualFirstChannel a d)
        (gaussianDualSecondChannel c b) z).det
        ∂Measure.pi (fun p : S × (K × L) ↦ circularGaussian (σ p.1)) :=
  integral_gaussianAffineMatrix_det_eq_of_equal_contractions_fintype D _ _ _ _ _ _
    (gaussianRankOneDeterminantContractions_eq σ a b c d)

end NHBandPoisson
