module

public import NHBandPoisson.CrossoverCyclicShearRowCovariance
public import NHBandPoisson.GinibreComplexIntervalSketch

/-! The real Gaussian path is read as the complex row that enters the
lower triangular prefix. This identifies the row on the original grid. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℝ (I×Fin 2)
local notation "V" => C(unitInterval,E)
local notation "P" => C(unitInterval,I→ℂ)

def crossoverConjugateShearReadout (p : E) (i : I) : ℂ :=
  star (Complex.mk (p (i,0)) (p (i,1)))

theorem continuous_crossoverConjugateShearReadout :
    Continuous (crossoverConjugateShearReadout (k:=k)) := by
  apply continuous_pi
  intro i
  have h (r s : ℝ) : Complex.mk r s=(r:ℂ)+(s:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  simp_rw [crossoverConjugateShearReadout,h]
  exact continuous_star.comp
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : I×Fin 2 ↦ ℝ) (i,0))).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : I×Fin 2 ↦ ℝ) (i,1))).mul continuous_const))

def crossoverConjugateShearPath (p : V) : P :=
  ⟨fun t ↦ crossoverConjugateShearReadout (p t),continuous_crossoverConjugateShearReadout.comp p.continuous⟩

theorem continuous_crossoverConjugateShearPath :
    Continuous (crossoverConjugateShearPath (k:=k)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_crossoverConjugateShearReadout.comp (continuous_fst.eval continuous_snd)

set_option maxHeartbeats 4300000 in
theorem crossoverConjugateShearPath_site_apply
    (A : J→M) (y : J→I→ℂ) (t : unitInterval) :
    crossoverConjugateShearPath
      (crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (A i)ᴴ)
        (ginibreSiteComplexRealification y)) t=
      star (∑ i : J,(quadraticRingPrefixWeight (l+1) (t:ℝ) i:ℂ) • ((A i)ᴴ *ᵥ y i)) := by
  let y₀ (i : J×I) := y i.1 i.2
  let z := ginibreComplexVectorRealification y₀
  let e := (Equiv.prodAssoc J I (Fin 2)).symm
  have hZ : ginibreSiteComplexRealification y=euclideanCoordinateReadout e z := by
    ext ⟨i,b,c⟩
    rw [euclideanCoordinateReadout_apply]
    rfl
  rw [hZ,crossoverGaussianBlockPrefixPath_reindex_shearRow,
    show crossoverConjugateShearPath _ t=crossoverConjugateShearReadout
      (crossoverGaussianRowDriverPath (crossoverProperComplexRealMatrixPath (crossoverShearRowPrefixMatrix A)) z t) from rfl,
    crossoverGaussianRowDriverPath_apply]
  change crossoverConjugateShearReadout
    (gaussianMatrixReadout (gaussianComplexMatrixRealification (crossoverShearRowPrefixMatrix A t))
      (ginibreComplexVectorRealification y₀))=_
  rw [gaussianMatrixReadout_realification_eq,← crossoverShearRowPrefixMatrix_mulVec A t y₀]
  funext i
  unfold crossoverConjugateShearReadout ginibreComplexVectorRealification
  simp [Complex.eta]

theorem crossoverConjugateShearPath_site_at_grid
    (A : J→M) (y : J→I→ℂ) (j : Fin (l+2)) :
    crossoverConjugateShearPath
      (crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (A i)ᴴ)
        (ginibreSiteComplexRealification y)) (crossoverGridEndpoint l j)=
      star (∑ i : J,if i.val<j.val then (A i)ᴴ *ᵥ y i else 0) := by
  rw [crossoverConjugateShearPath_site_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [quadraticRingPrefixWeight_at_grid_endpoint]
  split_ifs <;> simp

end NHBandPoisson
