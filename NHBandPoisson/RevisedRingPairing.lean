module

public import NHBandPoisson.RevisedRingPencil
public import NHBandPoisson.RevisedOpenCofactor
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Appendix C.6, Step 2. The two path pairings can be separated by
subtracting the signed cofactor on M from the absolute one on K. At every
step of (C.9) the pairing which uses the auxiliary rank-one entry first
contributes two copies of an ordinary adjugate. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedRing

variable {I : Type*} {n : ℕ}

abbrev EdgeMat (I : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) (MvPolynomial I ℝ)

/-- On a ring, deleting any one edge allows a consistent sign choice. -/
def SignsAfterDeletion (K M : EdgeMat I n) : Prop :=
  ∀ i, ∃ u : Fin n → ℝ, (∀ j, |u j| = 1) ∧
    ∀ j k, j ≠ i → k ≠ i → K j k = C (u j * u k) * M j k

abbrev minorAt (M : EdgeMat I (n+1)) (i : Fin (n+1)) : EdgeMat I n :=
  M.submatrix i.succAbove i.succAbove

private theorem coeff_add (p q : MvPolynomial I ℝ) (d : I →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by simp

variable {K M : EdgeMat I (n+1)}

theorem SignsAfterDeletion.minor (h : SignsAfterDeletion K M) (i : Fin (n+1)) :
    SignsAfterDeletion (minorAt K i) (minorAt M i) := by
  obtain ⟨u, hu, he⟩ := h i
  exact fun _ ↦ ⟨u ∘ i.succAbove, fun _ ↦ hu _, fun j k _ _ ↦
    he _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)⟩

theorem SignsAfterDeletion.adj (h : SignsAfterDeletion K M)
    (hm : HasBarrier M (fun _ ↦ 1)) (i : Fin (n+1)) (j k : Fin n) :
    AbsLe ((minorAt K i).adjugate j k) ((minorAt M i).adjugate j k) := by
  obtain ⟨u, hu, he⟩ := h i
  have hsign := RevisedOpen.conjugate_sign (M := minorAt M i) (K := minorAt K i)
    (u ∘ i.succAbove) (fun _ ↦ hu _)
    (fun j k ↦ he _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _))
  have hpos := (hm.principal (f := i.succAbove) Fin.succAbove_right_injective).adj_nonneg j k
  intro d
  rw [hsign.2, abs_of_nonneg (hpos d)]

/-- Excess over the signed cofactor, controlled by the crossed pairing. -/
def pairingLoss {m : ℕ} (K M : EdgeMat I m) (i j : Fin m) :=
  absCoeff (constrainedAdj K i j) - constrainedAdj M i j

theorem pairingLoss_diag (hs : SignsAfterDeletion K M) (hm : HasBarrier M (fun _ ↦ 1))
    (i : Fin (n+1)) : Le (pairingLoss K M i i) 0 := by
  unfold pairingLoss
  rw [constrainedAdj_diag, constrainedAdj_diag, constrainedDet_eq, constrainedDet_eq]
  have h := AbsLe.sum (t := univ) (fun j _ ↦ AbsLe.sum (t := univ) (fun k _ ↦ hs.adj hm i j k))
  intro d
  rw [coeff_sub, coeff_absCoeff]
  exact sub_nonpos.mpr (h d)

private theorem abs_sub_le_pairing {p q a b : MvPolynomial I ℝ}
    (hp : AbsLe p q) (ha : AbsLe a b) : AbsLe (p-a) (q+b) := by
  intro d
  rw [coeff_sub,coeff_add]
  exact (abs_sub _ _).trans (add_le_add (hp d) (ha d))

theorem pairingLoss_step (hs : SignsAfterDeletion K M) (hm : HasBarrier M (fun _ ↦ 1))
    (ho : ∀ i j, i ≠ j → AbsLe (-K i j) (-M i j)) (i : Fin (n+1)) (j : Fin n) :
    Le (pairingLoss K M i (i.succAbove j))
      (∑ k, (-M i (i.succAbove k) * pairingLoss (minorAt K i) (minorAt M i) k j +
        2 * (minorAt M i).adjugate k j)) := by
  have h := AbsLe.sum (t := univ) fun k _ ↦ abs_sub_le_pairing
    ((ho i (i.succAbove k) (Fin.ne_succAbove i k)).mul
      (show AbsLe (constrainedAdj (minorAt K i) k j)
        (absCoeff (constrainedAdj (minorAt K i) k j)) from
          fun d ↦ by rw [coeff_absCoeff]))
    (hs.adj hm i k j)
  unfold pairingLoss
  rw [constrainedAdj_step, constrainedAdj_step]
  intro d
  rw [coeff_sub,coeff_absCoeff, sub_le_iff_le_add, ← coeff_add, ← sum_add_distrib]
  refine (h d).trans_eq ?_
  apply congrArg (fun f : MvPolynomial I ℝ ↦ f.coeff d)
  exact sum_congr rfl fun _ _ ↦ by unfold minorAt; ring

def adjMass {m : ℕ} (M : EdgeMat I m) (i : Fin m) := ∑ j, M.adjugate i j

theorem adjMass_step (M : EdgeMat I (n+1)) (i : Fin (n+1)) :
    adjMass M i = (minorAt M i).det +
      ∑ k, (-M i (i.succAbove k)) * adjMass (minorAt M i) k := by
  unfold adjMass minorAt
  rw [i.sum_univ_succAbove, adj_diag]
  simp_rw [adj_step, mul_sum]
  rw [sum_comm]

end NHBandPoisson.RevisedRing
