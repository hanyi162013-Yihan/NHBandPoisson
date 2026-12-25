module

public import NHBandPoisson.GinibreGreedyGlobalTransfer
public import NHBandPoisson.GinibreFrameActualPrefix

/-! Tensoring the cut and reset propagators with the identity on the
second flag index leaves entry bounds unchanged. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {L k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => Mˣ
local notation "J" => Fin L
local notation "K" => Fin (L+1)
local notation "N" => J × (F × F)

theorem ginibreTransferPrefix_eq_frameTriangularPrefix
    (x : J → HermitianMatrixCoordinates (k+1)) (i : J) :
    ginibreTransferPrefix (fun j ↦ ginibreFrameTriangularUnit (x j)) i =
      (ginibreFrameTriangularPrefix x i).val := by
  unfold ginibreTransferPrefix ginibreTransferBetweenCuts ginibreFrameTriangularPrefix
  change ((List.ofFn (ginibreIntervalSlice _ 0 i.val i.isLt.le)).prod : U).val = _
  rw [ginibreIntervalSlice_zero_eq_prefix]

theorem ginibreTransferPrefix_eq_actualTangentPrefix {n : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) (i : Fin (n+1)) :
    ginibreTransferPrefix (fun j ↦ ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x j)) i =
      (ginibreFrameActualTangentPrefix x i).val :=
  ginibreTransferPrefix_eq_frameTriangularPrefix _ _

def ginibreTensorTransferPrefix (g : J → U) (i : J) : Matrix (F × F) (F × F) ℂ :=
  ginibreTransferPrefix g i ⊗ₖ (1 : M)

private theorem ginibreTensorTransferPrefix_adjoint_mul (g : J → U) (a b : J) :
    (ginibreTensorTransferPrefix g a)ᴴ*(ginibreTensorTransferPrefix g b)⁻¹ᴴ =
      ((ginibreTransferPrefix g a)ᴴ*(ginibreTransferPrefix g b)⁻¹ᴴ) ⊗ₖ (1 : M) := by
  simp only [ginibreTensorTransferPrefix,Matrix.inv_kronecker,inv_one,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem ginibreTensorCutVolterra_apply (g : J → U) (a b : N) :
    ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g) a b =
      ginibreCutVolterraMatrix (ginibreTransferPrefix g) (a.1,a.2.1) (b.1,b.2.1)*
        (1 : M) a.2.2 b.2.2 := by
  unfold ginibreCutVolterraMatrix
  by_cases h : b.1 < a.1
  · rw [ite_eq_left h,ite_eq_left h,ginibreTensorTransferPrefix_adjoint_mul]
    rfl
  · simp only [h,ite_false,zero_mul]

theorem ginibreTensorResetVolterra_apply (g : J → U)
    (f : GinibreLineInterval L → ℝ) (τ : ℝ) (a b : N) :
    ginibreResetVolterraMatrix (ginibreTensorTransferPrefix g) (ginibreGreedySiteInterval f τ)
      (fun s ↦ s.val.val.1.val) a b =
      ginibreResetVolterraMatrix (ginibreTransferPrefix g) (ginibreGreedySiteInterval f τ)
        (fun s ↦ s.val.val.1.val) (a.1,a.2.1) (b.1,b.2.1) * (1 : M) a.2.2 b.2.2 := by
  unfold ginibreResetVolterraMatrix
  by_cases h : (ginibreGreedySiteInterval f τ a.1).val.val.1.val ≤ b.1.val ∧ b.1 < a.1
  · rw [ite_eq_left h,ite_eq_left h,ginibreTensorTransferPrefix_adjoint_mul]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,zero_mul]

theorem exists_ginibreFrameGreedyTensorVolterra_bounds
    (k : ℕ) {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n : ℕ} (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
      x ∈ ginibreFrameClippingBox ε →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let f := ginibreFrameTangentIntervalTransferLog x
      let H := ginibreTensorTransferPrefix g
      let R := ginibreCutVolterraMatrix H
      let R₀ := ginibreResetVolterraMatrix H (ginibreGreedySiteInterval f τ) (fun s ↦ s.val.val.1.val)
      (∀ a b, ‖R₀ a b‖ ≤ B) ∧
        (∀ a b, ‖(R-R₀) a b‖ ≤ ((k+1:ℝ)*B)^(ginibreGreedyIntervalCount f τ)) := by
  obtain ⟨C,_hC,hCwithin⟩ := exists_ginibreFrameGreedyTransferWithin_le k hε hτ
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro n x hx g f H R R₀
  have hWithin (s : GinibreLineInterval (n+1)) (hs : s ∈ ginibreGreedyIntervalPartition f τ)
      {a b : Fin (n+2)} (ha : s.val.1 ≤ a) (hab : a ≤ b) (hb : b ≤ s.val.2) :
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val ≤ B :=
    (hCwithin x hx s hs ha hab hb).trans (le_max_right _ _)
  constructor
  · intro a b
    change ‖ginibreResetVolterraMatrix (ginibreTensorTransferPrefix g)
      (ginibreGreedySiteInterval f τ) (fun s ↦ s.val.val.1.val) a b‖ ≤ B
    rw [ginibreTensorResetVolterra_apply,norm_mul]
    by_cases h : a.2.2 = b.2.2
    · simpa only [Matrix.one_apply,ite_eq_left h,norm_one,mul_one] using
        norm_ginibreGreedyResetVolterra_apply_le g f τ (zero_le_one.trans hB) hWithin
          (a.1,a.2.1) (b.1,b.2.1)
    · simpa only [Matrix.one_apply_ne h,norm_zero,mul_zero] using (zero_le_one.trans hB)
  · intro a b
    change ‖(ginibreCutVolterraMatrix H - ginibreResetVolterraMatrix H
      (ginibreGreedySiteInterval f τ) (fun s ↦ s.val.val.1.val)) a b‖ ≤ _
    rw [Matrix.sub_apply,show H=ginibreTensorTransferPrefix g from rfl,
      ginibreTensorCutVolterra_apply,ginibreTensorResetVolterra_apply,← sub_mul,norm_mul]
    by_cases h : a.2.2 = b.2.2
    · simpa only [Matrix.one_apply,ite_eq_left h,norm_one,mul_one,Matrix.sub_apply] using
        norm_ginibreGreedyCutVolterra_sub_reset_apply_le g f τ hB hWithin (a.1,a.2.1) (b.1,b.2.1)
    · rw [Matrix.one_apply_ne h,norm_zero,mul_zero]
      positivity

end NHBandPoisson
