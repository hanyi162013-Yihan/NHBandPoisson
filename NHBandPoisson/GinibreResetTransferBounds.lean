module

public import NHBandPoisson.GinibreResetVolterra
public import NHBandPoisson.GinibreFrameGreedyLocalTransfer
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The cut Volterra entries are adjoints of interval transfers.
Resetting at a greedy cut restricts every nonzero entry to a single piece. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise Kronecker

namespace NHBandPoisson

variable {L k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => Mˣ
local notation "J" => Fin L
local notation "K" => Fin (L+1)
local notation "N" => J × F

def ginibreTransferPrefix (g : J → U) (i : J) : M :=
  (ginibreTransferBetweenCuts g 0 i.castSucc).val

theorem ginibreTransferPrefix_adjoint_mul_inv_adjoint
    (g : J → U) {a b : J} (hab : a ≤ b) :
    (ginibreTransferPrefix g b)ᴴ*(ginibreTransferPrefix g a)⁻¹ᴴ =
      (ginibreTransferBetweenCuts g a.castSucc b.castSucc).valᴴ := by
  rw [← Matrix.conjTranspose_mul,ginibreTransferPrefix,ginibreTransferPrefix,
    ← ginibreFrameMatrixUnits_inv_val,← Units.val_mul]
  congr 2
  rw [← ginibreTransferBetweenCuts_mul g (Fin.zero_le _) (show a.castSucc ≤ b.castSucc from hab),
    ← mul_assoc,inv_mul_cancel,one_mul]

theorem norm_ginibreTransfer_adjoint_apply_le
    (g : J → U) (a b : K) (i j : F) :
    ‖(ginibreTransferBetweenCuts g a b).valᴴ i j‖ ≤
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val := by
  rw [Matrix.conjTranspose_apply,norm_star]
  exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem norm_ginibreGreedyResetVolterra_apply_le (g : J → U)
    (f : GinibreLineInterval L → ℝ) (τ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hWithin : ∀ s ∈ ginibreGreedyIntervalPartition f τ, ∀ {a b : K},
      s.val.1 ≤ a → a ≤ b → b ≤ s.val.2 →
      ginibreMatrixTransferSize (ginibreTransferBetweenCuts g a b).val ≤ B)
    (a b : N) :
    ‖ginibreResetVolterraMatrix (ginibreTransferPrefix g)
      (ginibreGreedySiteInterval f τ) (fun s ↦ s.val.val.1.val) a b‖ ≤ B := by
  unfold ginibreResetVolterraMatrix
  split
  next h =>
    let s := ginibreGreedySiteInterval f τ a.1
    have hb : s.val.val.1 ≤ b.1.castSucc := h.1
    have hba : b.1.castSucc ≤ a.1.castSucc := h.2.le
    have ha : a.1.castSucc ≤ s.val.val.2 :=
      (Finset.mem_Ico.mp (mem_ginibreCutInterval.mp (ginibreGreedySiteInterval_mem f τ a.1))).2.le
    rw [ginibreTransferPrefix_adjoint_mul_inv_adjoint g h.2.le]
    exact (norm_ginibreTransfer_adjoint_apply_le g _ _ _ _).trans
      (hWithin s.val s.property hb hba ha)
  next =>
    simpa only [norm_zero] using hB

theorem exists_norm_ginibreFrameGreedyResetVolterra_apply_le
    (k : ℕ) {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
      x ∈ ginibreFrameClippingBox ε →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      ∀ a b, ‖ginibreResetVolterraMatrix (ginibreTransferPrefix g)
        (ginibreGreedySiteInterval (ginibreFrameTangentIntervalTransferLog x) τ)
        (fun s ↦ s.val.val.1.val) a b‖ ≤ B := by
  obtain ⟨B,hB,hWithin⟩ := exists_ginibreFrameGreedyTransferWithin_le k hε hτ
  refine ⟨B,hB,?_⟩
  intro n x hx g a b
  exact norm_ginibreGreedyResetVolterra_apply_le g _ τ hB.le
    (fun s hs _ _ ha hab hb ↦ hWithin x hx s hs ha hab hb) a b

end NHBandPoisson
