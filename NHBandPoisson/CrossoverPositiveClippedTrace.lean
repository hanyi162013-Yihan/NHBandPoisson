module

public import NHBandPoisson.CrossoverPositiveDefectVolterraTransfer
public import NHBandPoisson.GinibreRingClosedFrameEnergy

/-! Cutting a positive increment removes its linear diagonal term.
The exact closed diagonal sum bounds the remaining linear trace by
the costs at the deleted sites. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix F F ℂ

def crossoverPositiveClippedCoordinates (x : J → X) (D : Finset J) (i : J) : X :=
  if i∈D then 0 else x i

theorem ginibreFrameTriangular_crossoverPositiveClippedCoordinates (x : J → X) (D : Finset J) (i : J) :
    ginibreFrameTriangular (crossoverPositiveClippedCoordinates x D i) =
      (crossoverPositiveClippedTransfer x D i).val := by
  by_cases h : i∈D <;> simp [crossoverPositiveClippedCoordinates,crossoverPositiveClippedTransfer,h]

theorem abs_ginibreFrameDiagonalLog_le_positiveDefectSiteCost (x : X) (i : F) :
    |x.1 i/2| ≤ (1+crossoverPositiveDefectSiteCost x/schurScalarCoercivityConstant)/2 := by
  let C := (1+crossoverPositiveDefectSiteCost x/schurScalarCoercivityConstant)/2
  obtain ⟨h,hi⟩ := ginibreFrameTriangular_norms_le_exp_positiveDefectSiteCost x
  have h₁ : Real.exp (x.1 i/2) ≤ Real.exp C := by
    have hm := (norm_entry_le_ginibreL2OperatorNorm (ginibreFrameTriangular x) i i).trans h
    rw [ginibreFrameTriangular_diag,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)] at hm
    exact hm
  have h₂ : Real.exp (-(x.1 i/2)) ≤ Real.exp C := by
    have hm := (norm_entry_le_ginibreL2OperatorNorm (ginibreFrameTriangular x)⁻¹ i i).trans hi
    rw [ginibreFrameTriangular_inv_diag,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)] at hm
    exact hm
  change |x.1 i/2| ≤ C
  exact abs_le.mpr ⟨neg_le.mp (Real.exp_le_exp.mp h₂),Real.exp_le_exp.mp h₁⟩

private theorem norm_sum_exp_minus_one_le_sq_add_linear (u : J → F → ℝ)
    (hu : ∀ i j, |u i j| ≤ 1) :
    ‖∑ i, ∑ j, ((Real.exp (u i j):ℂ)-1)‖ ≤
      (∑ i, ∑ j, (u i j)^2) + ‖∑ i, ∑ j, (u i j:ℂ)‖ := by
  have he : (∑ i, ∑ j, ((Real.exp (u i j):ℂ)-1)) =
      (∑ i, ∑ j, ((Real.exp (u i j)-1-u i j:ℝ):ℂ)) + (∑ i, ∑ j, (u i j:ℂ)) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_one,Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_sum_le _ _).trans ?_) _)
  refine Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_exp_sub_one_sub_id_le (hu i j)

set_option maxHeartbeats 3200000 in
theorem norm_sum_trace_crossoverPositiveClippedTransfer_minus_one_le
    (x : J → X) (D : Finset J) (hClosed : ∀ j, (∑ i, (x i).1 j)=0)
    (hSmall : ∀ i∉D, ∀ j, |(x i).1 j/2| ≤ 1) :
    let y := crossoverPositiveClippedCoordinates x D
    let f (i : J) := (crossoverPositiveClippedTransfer x D i).val
    let E := ∑ i, ∑ j, ((y i).1 j/2)^2
    let L := (k+1:ℝ)*(∑ i∈D, (1+crossoverPositiveDefectSiteCost (x i)/schurScalarCoercivityConstant))/2
    ‖∑ i, (f i-1).trace‖ ≤ E+L ∧ ‖∑ i, ((f i)⁻¹-1).trace‖ ≤ E+L := by
  intro y f E L
  let u (i : J) (j : F) := (x i).1 j/2
  let v (i : J) (j : F) := (y i).1 j/2
  have hv (i : J) (j : F) : |v i j| ≤ 1 := by
    by_cases hi : i∈D
    · simp [v,y,crossoverPositiveClippedCoordinates,hi]
    · exact (by simpa only [v,y,crossoverPositiveClippedCoordinates,ite_eq_right hi] using hSmall i hi j)
  have hu (j : F) : ∑ i, u i j = 0 := by simp only [u,← Finset.sum_div,hClosed,zero_div]
  have huSum : ∑ i, ∑ j, (u i j:ℂ) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Complex.ofReal_sum,hu,Complex.ofReal_zero,Finset.sum_const_zero]
  have hKeep : (∑ i, ∑ j, (v i j:ℂ)) = -(∑ i∈D, ∑ j, (u i j:ℂ)) := by
    apply eq_neg_of_add_eq_zero_left
    have hAdd : (∑ i, ∑ j, (v i j:ℂ)) + (∑ i∈D, ∑ j, (u i j:ℂ)) = ∑ i, ∑ j, (u i j:ℂ) := by
      have he : (∑ i∈D, ∑ j, (u i j:ℂ)) =
          ∑ i : J, if i∈D then ∑ j, (u i j:ℂ) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
      rw [he,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈D <;> simp [v,y,u,crossoverPositiveClippedCoordinates,hi]
    exact hAdd.trans huSum
  have hNorm : ‖∑ i, ∑ j, (v i j:ℂ)‖ ≤ L := by
    rw [hKeep,norm_neg]
    calc
      _ ≤ ∑ i ∈ D, ∑ j : F, ((1+crossoverPositiveDefectSiteCost (x i)/
          schurScalarCoercivityConstant)/2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_))
        apply Finset.sum_le_sum
        intro j _
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact abs_ginibreFrameDiagonalLog_le_positiveDefectSiteCost (x i) j
      _ = L := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        unfold L
        simp only [div_eq_mul_inv,← mul_assoc]
        rw [← Finset.sum_mul,← Finset.mul_sum]
  have hPos := (norm_sum_exp_minus_one_le_sq_add_linear v hv).trans (add_le_add_right hNorm _)
  have hNeg := norm_sum_exp_minus_one_le_sq_add_linear (fun i j => -v i j)
    (fun i j => by simpa only [abs_neg] using hv i j)
  simp only [neg_sq,Complex.ofReal_neg,Finset.sum_neg_distrib,norm_neg] at hNeg
  have hf (i : J) : f i = ginibreFrameTriangular (y i) :=
    (ginibreFrameTriangular_crossoverPositiveClippedCoordinates x D i).symm
  constructor
  · simpa only [hf,Matrix.trace,Matrix.diag,Matrix.sub_apply,Matrix.one_apply_eq,
      ginibreFrameTriangular_diag,v,E] using hPos
  · simpa only [hf,Matrix.trace,Matrix.diag,Matrix.sub_apply,Matrix.one_apply_eq,
      ginibreFrameTriangular_inv_diag,v,E] using hNeg.trans (add_le_add_right hNorm _)

end NHBandPoisson
