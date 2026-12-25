module

public import PeriodicBands.KernelDeterminantFactor
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Data.Finset.Sort

/-! # The exact actual square determinant after a retained row partition -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def orderedComplementEmbedding {w n : ℕ} (I : Finset (Fin w)) (hI : I.card = n) : Fin (w - n) ↪o Fin w :=
  Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])

def orderedRowPartitionEquiv {w n : ℕ} (I : Finset (Fin w)) (hI : I.card = n) :
    (Fin n ⊕ Fin (w - n)) ≃ Fin w :=
  let en := (I.orderIsoOfFin hI).toEquiv
  let ec : (Iᶜ : Finset (Fin w)) ≃ {i : Fin w // i ∉ I} :=
    Equiv.subtypeEquivRight (fun i => Finset.mem_compl)
  let em := ((Iᶜ).orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])).toEquiv.trans ec
  (Equiv.sumCongr en em).trans (Equiv.sumCompl (fun i : Fin w => i ∈ I))

theorem orderedRowPartitionEquiv_inl {w n : ℕ} (I : Finset (Fin w)) (hI : I.card = n) (i : Fin n) :
    orderedRowPartitionEquiv I hI (Sum.inl i) = I.orderEmbOfFin hI i := rfl

theorem orderedRowPartitionEquiv_inr {w n : ℕ} (I : Finset (Fin w)) (hI : I.card = n) (i : Fin (w - n)) :
    orderedRowPartitionEquiv I hI (Sum.inr i) = orderedComplementEmbedding I hI i := rfl

theorem actual_row_partition_kernel_factorization {w n : ℕ} (M : Matrix (Fin w) (Fin w) ℂ)
    (I : Finset (Fin w)) (hI : I.card = n)
    (hGram : ((M.submatrix (I.orderEmbOfFin hI) id) *
      (M.submatrix (I.orderEmbOfFin hI) id).conjTranspose).PosDef) :
    ∃ Q : Matrix (Fin w) (Fin (w - n)) ℂ, Q.conjTranspose * Q = 1 ∧
      Q * Q.conjTranspose = rowKernelMatrix (M.submatrix (I.orderEmbOfFin hI) id) ∧
      (M.submatrix (I.orderEmbOfFin hI) id) * Q = 0 ∧
      ‖M.det‖ = rectangularVolume (M.submatrix (I.orderEmbOfFin hI) id) *
        ‖((M.submatrix (orderedComplementEmbedding I hI) id) * Q).det‖ := by
  let A := M.submatrix (I.orderEmbOfFin hI) id
  let B := M.submatrix (orderedComplementEmbedding I hI) id
  obtain ⟨Q, hQ, hProjection, hAQ⟩ := full_row_rank_kernel_frame A hGram
  have hRows : Matrix.fromRows A B = M.submatrix (orderedRowPartitionEquiv I hI) id := by
    ext i j
    cases i <;> rfl
  refine ⟨Q, hQ, hProjection, hAQ, ?_⟩
  exact determinant_norm_kernel_factorization M A B (orderedRowPartitionEquiv I hI) hRows hGram Q hProjection

end PeriodicBands
