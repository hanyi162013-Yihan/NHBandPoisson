module

public import NHBandPoisson.PoissonDirectionRingLongAngular
public import NHBandPoisson.PoissonDirectionRingGamma
public import NHBandPoisson.PoissonShiftShareEvent
public import NHBandPoisson.KernelProjectedGram

/-! Exact rotation of the single-row residue. At a simple eigenvalue
the adjugate is the product of the right and left pinned vectors.
The row mark transforms as a single left squared coordinate and the
share in the Gaussian correction as a single right squared coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate

namespace NHBandPoisson.DirectionRing

variable {W n : ℕ} {A : BandMatrix W n} {z : ℂ}

def leftPin (A : BandMatrix W n) (z : ℂ) (i : Site W n) : BandVector W n :=
  fun j ↦ conj (pinnedRowCandidate Aᵀ z i j)

theorem pin_pos (hW : 0 < W) (hA : (z,A) ∈ boxSpectralRegularSet W n) (i : Site W n) :
    (∀ b, 0 < blockMass (pinnedRowCandidate A z i) b) ∧
    (∀ b, 0 < blockMass (leftPin A z i) b) := by
  have hm (j) := (eval_principalMinor_charpoly_ne_zero_iff A j z).mp (hA.2.2 j)
  have he (j : Site W n) := spectralResidueProjector_diag_ne_zero A hA.1 hA.2.1 j (hm j)
  constructor
  · apply blockMass_pos_of_coords_ne_zero hW
    intro j hj
    apply he j
    rw [spectralResidueProjector_entry_eq_pinnedProduct A hA.2.1 i j j (hm i),hj,mul_zero,zero_mul]
  · apply blockMass_pos_of_coords_ne_zero hW
    intro j hj
    have hj' : pinnedRowCandidate Aᵀ z i j = 0 := (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hj
    apply he j
    rw [spectralResidueProjector_entry_eq_pinnedProduct A hA.2.1 i j j (hm i),hj',mul_zero]

theorem rotateVector_mass (U : Rotation W n) (v : BandVector W n) (j : Fin n) :
    blockMass (rotateVector U v) j = blockMass v j :=
  blockMass_diagonalBlockMatrix_mulVec _ (fun b ↦ complexUnitary_conjTranspose_mul (U b)) v j

theorem rotated_residue (U : Rotation W n) (A : BandMatrix W n) (z : ℂ) :
    spectralResidueProjector (unitaryBlockConjugation U A) z =
      unitaryBlockConjugation U (spectralResidueProjector A z) := by
  let D := diagonalBlockMatrix (fun b ↦ (U b).val)
  have hD : D * Dᴴ = 1 :=
    diagonalBlockMatrix_mul_conjTranspose _ (fun b ↦ complexUnitary_mul_conjTranspose (U b))
  have he : z • 1 - unitaryBlockConjugation U A = D * (z • 1 - A) * Dᴴ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hD]
    rfl
  rw [spectralResidueProjector,charpoly_unitaryBlockConjugation,he,adjugate_unitary_conjugation _ _ hD]
  change _ = D * ((A.charpoly.derivative.eval z)⁻¹ • (z • 1 - A).adjugate) * Dᴴ
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem rotated_residue_entry (hA : (z,A) ∈ boxSpectralRegularSet W n) (i : Site W n)
    (U : Rotation W n) (j : Site W n) :
    spectralResidueProjector (unitaryBlockConjugation U A) z j i =
      (spectralResidueProjector A z i i * conj (rotateVector U (leftPin A z i) i)) *
        rotateVector U (pinnedRowCandidate A z i) j := by
  let D := diagonalBlockMatrix (fun b ↦ (U b).val)
  let P := spectralResidueProjector A z
  have hm := (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (hA.2.2 i)
  rw [rotated_residue]
  change (D * P * Dᴴ) j i =
    (P i i * conj ((D *ᵥ leftPin A z i) i)) * (D *ᵥ pinnedRowCandidate A z i) j
  have he (a b) : P a b = P i i * pinnedRowCandidate A z i a * pinnedRowCandidate Aᵀ z i b :=
    spectralResidueProjector_entry_eq_pinnedProduct A hA.2.1 i a b hm
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.mulVec,dotProduct,
    leftPin,map_sum,map_mul,starRingEnd_apply,star_star,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [he b a]
  ring

def rowMark (i : Site W n) (A : BandMatrix W n) (z : ℂ) :=
  gaussianRowSpectralMark W A z i (Function.Embedding.subtype (fun k ↦ support W n (i,k)))

def rowFactor (i : Site W n) (A : BandMatrix W n) (z : ℂ) :=
  ENNReal.ofReal (‖spectralResidueProjector A z i i‖^2 * blockMass (leftPin A z i) i.1 *
    neighborhoodMass (pinnedRowCandidate A z i) i.1 / (3*(W:ℝ)^2))

set_option maxHeartbeats 1300000 in
theorem rotated_row_data (hW : 0 < W) (hn : 4 ≤ n) (i : Site W n)
    (hA : (z,A) ∈ boxSpectralRegularSet W n)
    (U : Rotation W n) (hB : (z,unitaryBlockConjugation U A) ∈ boxSpectralRegularSet W n) :
    rowMark i (unitaryBlockConjugation U A) z =
      rowFactor i A z * ENNReal.ofReal (W*angularShare i (leftPin A z i) U) ∧
    probeMatrixShare i z (unitaryBlockConjugation U A) =
      angularShare i (pinnedRowCandidate A z i) U := by
  let B := unitaryBlockConjugation U A
  let v := pinnedRowCandidate A z i
  let u := leftPin A z i
  let R := rotateVector U v
  let t := spectralResidueProjector A z i i * conj (rotateVector U u i)
  have hm := (eval_principalMinor_charpoly_ne_zero_iff B i z).mp (hB.2.2 i)
  have he (j) : spectralResidueProjector B z j i = t * R j := rotated_residue_entry hA i U j
  have ht : t * R i ≠ 0 := (he i).symm ▸ spectralResidueProjector_diag_ne_zero B hB.1 hB.2.1 i hm
  have hr : R = R i • pinnedRowCandidate B z i := by
    funext j
    apply mul_left_cancel₀ (left_ne_zero_of_mul ht)
    rw [← he,spectralResidueProjector_entry_eq_pinnedColumn B hB.2.1 i j i hm,he i,mul_assoc]
    rfl
  constructor
  · change gaussianRowSpectralMark W B z i (Function.Embedding.subtype
      (fun j ↦ Adjacent i.1 j.1)) = _
    rw [gaussianRowSpectralMark_eq_columnProjectorMass Adjacent hW B z i hB.2.1 hm]
    simp_rw [he,norm_mul,mul_pow]
    rw [← Finset.mul_sum,rowSupportMass_eq_neighborhoodMass hW (by omega)]
    have hR : neighborhoodMass R i.1 = neighborhoodMass v i.1 := by
      simp only [R,neighborhoodMass,rotateVector_mass]
    rw [hR]
    have hpos : 0 < blockMass u i.1 := (pin_pos hW hA i).2 _
    have hw : 0 < (W:ℝ) := by positivity
    have hv : 0 ≤ neighborhoodMass v i.1 := by unfold neighborhoodMass blockMass; positivity
    unfold rowFactor
    rw [angularShare_eq,← ENNReal.ofReal_mul]
    · unfold t
      rw [norm_mul,Complex.norm_conj,mul_pow]
      apply congrArg ENNReal.ofReal
      change _ = ‖spectralResidueProjector A z i i‖^2 * blockMass u i.1 *
        neighborhoodMass v i.1 / (3*(W:ℝ)^2) * (W * (‖rotateVector U u i‖^2 / blockMass u i.1))
      field_simp
    · unfold neighborhoodMass blockMass
      positivity
  · rw [angularShare_eq]
    change ‖pinnedRowCandidate B z i i‖^2 / blockMass (pinnedRowCandidate B z i) i.1 =
      ‖R i‖^2 / blockMass v i.1
    have hmass : blockMass v i.1 = ‖R i‖^2*blockMass (pinnedRowCandidate B z i) i.1 := by
      rw [← rotateVector_mass U v]
      refine (congrArg (fun x ↦ blockMass x i.1) hr).trans ?_
      simp only [blockMass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
    rw [hmass,pinnedRowCandidate_at_pin,norm_one,one_pow]
    have hri : R i ≠ 0 := right_ne_zero_of_mul ht
    field_simp

end NHBandPoisson.DirectionRing
