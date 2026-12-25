module

public import NHBandPoisson.CrossoverSourceTraceZeroCross
public import NHBandPoisson.GinibrePositiveFrameCyclicExpansion

/-! The uncentered quadratic positive source cross term is the
conjugate of an exact product of three neighboring Gram increments. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverSourcePositiveLocalGramProduct (a b c : Mˣ) : M :=
  let A := frameMassGram a - 1
  let B := (a : M) * (frameMassGram b - 1) * (a : M)ᴴ
  let C := 1 - frameMassGram c⁻¹
  A * (A + B + C)

omit [Fintype I] in
private theorem frameMassGram_relative (H : I → Mˣ) (i j : I) :
    ((H i : M)⁻¹ * frameMassGram (H j) * ((H i : M)⁻¹)ᴴ) = frameMassGram ((H i)⁻¹ * H j) := by
  simp only [frameMassGram,Units.val_mul,Matrix.coe_units_inv,Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype I] in
private theorem frameMassGram_product_sub (a b : Mˣ) :
    frameMassGram (a*b) - frameMassGram a = (a : M) * (frameMassGram b - 1) * (a : M)ᴴ := by
  simp only [frameMassGram,Units.val_mul,Matrix.conjTranspose_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul, Matrix.mul_assoc]

set_option maxHeartbeats 3400000 in
theorem crossoverRingFrameCrossQuadratic_eq_localGramProduct
    (e : Equiv.Perm I) (H : I → Mˣ) :
    let F := frameMassGram ∘ H
    let g := frameMassIncrement e H
    crossoverRingFrameCrossQuadratic e F =
      ∑ i, (H i : M) * crossoverSourcePositiveLocalGramProduct (g i) (g (e i)) (g (e.symm i)) * (H i : M)⁻¹ := by
  intro F g
  rw [crossoverRingFrameCrossQuadratic_eq_conjugated e F (fun i ↦ (H i : M))
    (fun _ ↦ rfl) (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (H i).isUnit)]
  apply Finset.sum_congr rfl
  intro i _
  let B (A : M) := (H i : M)⁻¹ * A * ((H i : M)⁻¹)ᴴ
  have hB (j : I) : B (F j) = frameMassGram ((H i)⁻¹ * H j) := frameMassGram_relative H i j
  have hBa (C D : M) : B (C-D) = B C-B D := by unfold B; rw [Matrix.mul_sub,Matrix.sub_mul]
  have hId : B (F i) = 1 := by rw [hB,inv_mul_cancel]; simp [frameMassGram]
  have hNext : B (F (e i)) = frameMassGram (g i) := hB (e i)
  have hPrev : B (F (e.symm i)) = frameMassGram (g (e.symm i))⁻¹ := by
    rw [hB]
    congr 1
    simp [g,frameMassIncrement,_root_.mul_inv_rev]
  have hNextNext : B (F (e (e i))) = frameMassGram (g i*g (e i)) := by
    rw [hB]
    congr 1
    simp [g,frameMassIncrement,mul_assoc]
  have hSum : crossoverRingFrameDifferenceSum e F i = F (e (e i))-F (e.symm i) := by
    simp only [crossoverRingFrameDifferenceSum,crossoverRingFrameDifference,Equiv.apply_symm_apply]
    abel
  have hD : B (crossoverRingFrameDifference e F i) = frameMassGram (g i)-1 := by
    rw [crossoverRingFrameDifference,hBa,hNext,hId]
  have hT : B (crossoverRingFrameDifferenceSum e F i) =
      (frameMassGram (g i)-1) + (g i : M) * (frameMassGram (g (e i))-1) * (g i : M)ᴴ +
        (1-frameMassGram (g (e.symm i))⁻¹) := by
    rw [hSum,hBa,hPrev,hNextNext,← frameMassGram_product_sub]
    abel
  change (H i : M) * B (crossoverRingFrameDifference e F i) * B (crossoverRingFrameDifferenceSum e F i) * _ = _
  rw [hD,hT,crossoverSourcePositiveLocalGramProduct,Matrix.mul_assoc (H i : M)]

end NHBandPoisson
