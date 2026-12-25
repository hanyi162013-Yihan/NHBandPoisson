module

public import NHBandPoisson.GinibreFramePhysicalIncrements
public import NHBandPoisson.GinibreFrameTriangularTaylor
public import NHBandPoisson.GinibreFrameEnergyMoments

/-! Local closed-frame increments and their inverses are bounded by the
Frobenius size of the same coordinates used in the retained frame law. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

def ginibreFrameCoordinateSize (y : X) : ℝ :=
  Real.sqrt (ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates y))

theorem ginibreFrameCoordinateSize_nonneg (y : X) : 0≤ginibreFrameCoordinateSize y := Real.sqrt_nonneg _

theorem ginibreFrameCoordinateSize_sq (y : X) :
    (ginibreFrameCoordinateSize y)^2=ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates y) :=
  Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)

theorem abs_ginibreHermitianTangentComponent_le_size (y : X) (p : GinibreHermitianComponent (k+1)) :
    |ginibreHermitianTangentComponent y p|≤ginibreFrameCoordinateSize y := by
  apply (sq_le_sq₀ (abs_nonneg _) (ginibreFrameCoordinateSize_nonneg _)).mp
  rw [sq_abs,ginibreFrameCoordinateSize_sq,ginibreHermitianFrobeniusSq_eq_component]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (ginibreHermitianTangentComponent y j)) (Finset.mem_univ p)

theorem norm_ginibreFrameShear_le_size (y : X) : ‖ginibreFrameShear y‖≤ginibreFrameCoordinateSize y := by
  apply (sq_le_sq₀ (norm_nonneg _) (ginibreFrameCoordinateSize_nonneg _)).mp
  rw [ginibreFrameCoordinateSize_sq]
  refine (sq_norm_ginibreL2Operator_le_frobenius _).trans ?_
  unfold ginibreComplexFrobeniusSq
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  by_cases h : j < i
  · rw [hermitianMatrixOfCoordinates_below _ h]
    simp [ginibreFrameShear,h]
  · simp only [ginibreFrameShear,Matrix.of_apply,dite_eq_right h,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
    exact sq_nonneg _

theorem norm_ginibreFrameTriangular_and_inv_sub_one_le_size (y : X)
    (hSmall : ginibreFrameCoordinateSize y≤1/8) :
    ‖ginibreFrameTriangular y-1‖≤4*ginibreFrameCoordinateSize y ∧
      ‖(ginibreFrameTriangular y)⁻¹-1‖≤8*ginibreFrameCoordinateSize y := by
  let s := ginibreFrameCoordinateSize y
  let g := ginibreFrameTriangular y
  have hs := ginibreFrameCoordinateSize_nonneg y
  have hDiag (j : F) : |y.1 j/2|≤s := by
    have h := abs_ginibreHermitianTangentComponent_le_size y (.inl j)
    change |y.1 j|≤s at h
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
    linarith only [h,abs_nonneg (y.1 j)]
  have hG : ‖g-1‖≤4*s := (ginibreFrameTriangular_taylor y hs (hSmall.trans (by norm_num))
    (norm_ginibreFrameShear_le_size y) hDiag).2.2
  have hPerturb : ‖(1:M)⁻¹‖*‖g-1‖≤1/2 := by
    rw [inv_one,norm_one,one_mul]
    linarith only [hG,hSmall]
  obtain ⟨hD,hI⟩ := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) g (by simp)
    (show (1/2:ℝ)<1 by norm_num) hPerturb
  have hI' : ‖g⁻¹‖≤2 := by norm_num at hI; exact hI
  refine ⟨hG,?_⟩
  change ‖g⁻¹-1‖≤8*s
  rw [show g⁻¹-1=g⁻¹*(1-g) by rw [Matrix.mul_sub,Matrix.mul_one,Matrix.nonsing_inv_mul _ hD]]
  have hRev : ‖(1:M)-g‖≤4*s := by rw [norm_sub_rev]; exact hG
  exact (norm_mul_le _ _).trans ((mul_le_mul hI' hRev (norm_nonneg _) (by norm_num)).trans_eq (by ring))

theorem ginibreFrameCoordinateSize_le_clipping {ε : ℝ} (hε : 0≤ε) (x : U)
    (hx : x∈ginibreFrameClippingBox ε) (i : J) :
    ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤
      Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*ε := by
  let d := (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  let y := ginibreFrameClosedTangentField x i
  have hd : 0≤d := by unfold d; positivity
  apply (sq_le_sq₀ (ginibreFrameCoordinateSize_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε)).mp
  rw [ginibreFrameCoordinateSize_sq,ginibreHermitianFrobeniusSq_eq_component,mul_pow,Real.sq_sqrt hd]
  calc
    _ ≤ ∑ _ : GinibreHermitianComponent (k+1), ε^2 := Finset.sum_le_sum fun p _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i p) 2
    _ = _ := by simp [d,nsmul_eq_mul]

theorem sum_ginibreFrameDiagonalLogSquares_le_energy (y : J → X) :
    (∑ i, ∑ j : F, ((y i).1 j/2)^2)≤ginibreFrameFieldEnergy y := by
  unfold ginibreFrameFieldEnergy
  apply Finset.sum_le_sum
  intro i _
  rw [ginibreHermitianFrobeniusSq_eq_component,Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact Finset.sum_le_sum fun j _ ↦ by
    change ((y i).1 j/2)^2≤((y i).1 j)^2
    nlinarith only [sq_nonneg ((y i).1 j)]

end NHBandPoisson
