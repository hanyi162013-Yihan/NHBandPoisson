module

public import NHBandPoisson.RevisedRingPairing

/-! Summation of the crossed pairing of (C.10). All inequalities use
the monomial order of Appendix C.4. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedRing

variable {I : Type*} {n : ℕ}

private theorem two_nonneg : Nonneg (2 : MvPolynomial I ℝ) := by
  rw [one_add_one_eq_two.symm]
  exact ColumnPoly.Nonneg.one.add ColumnPoly.Nonneg.one

private theorem loss_step_sum {K M : EdgeMat I (n+1)}
    (hs : SignsAfterDeletion K M) (hm : HasBarrier M (fun _ ↦ 1))
    (ho : ∀ i j, i ≠ j → AbsLe (-K i j) (-M i j))
    {w : Fin (n+1) → MvPolynomial I ℝ} (hw : ∀ i, Nonneg (w i))
    (i : Fin (n+1)) :
    Le (∑ j, pairingLoss K M i j * w j)
      (∑ k, (-M i (i.succAbove k) *
          (∑ j, pairingLoss (minorAt K i) (minorAt M i) k j * w (i.succAbove j)) +
        2 * ∑ j, (minorAt M i).adjugate k j * w (i.succAbove j))) := by
  rw [i.sum_univ_succAbove]
  have hd := (pairingLoss_diag hs hm i).mul_right (hw i)
  rw [zero_mul] at hd
  have h := hd.add (Le.sum (t := univ) (fun j _ ↦
    (pairingLoss_step hs hm ho i j).mul_right (hw (i.succAbove j))))
  rw [zero_add] at h
  apply h.trans
  simp_rw [sum_mul]
  rw [sum_comm]
  apply Le.sum
  intro k _
  simp only [add_mul, mul_assoc, sum_add_distrib, mul_sum]
  exact Le.refl _

/-- One weighted endpoint pays for the second path. The other endpoint
will be summed using symmetry of M. -/
theorem pairingLoss_bound {K M : EdgeMat I n}
    (hs : SignsAfterDeletion K M) (hm : HasBarrier M (fun _ ↦ 1))
    (ho : ∀ i j, i ≠ j → AbsLe (-K i j) (-M i j))
    {w : Fin n → MvPolynomial I ℝ} (hw : ∀ i, Nonneg (w i))
    (hr : ∀ i, Le (w i) (∑ j, M i j)) (i : Fin n) :
    Le (∑ j, pairingLoss K M i j * w j) (C (2 * (n:ℝ)) * adjMass M i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hm' : HasBarrier (minorAt M i) (fun _ ↦ 1) :=
      hm.principal (f := i.succAbove) Fin.succAbove_right_injective
    have hr' (k : Fin n) : Le (w (i.succAbove k)) (∑ j, minorAt M i k j) :=
      (hr _).trans (by simpa [minorAt] using hm.rowsum_restrict (f := i.succAbove) Fin.succAbove_right_injective k)
    have h₁ (k : Fin n) := ih (hs.minor i) hm'
      (fun _ _ h ↦ ho _ _ (Fin.succAbove_right_injective.ne h))
      (w := w ∘ i.succAbove) (fun _ ↦ hw _) hr' k
    have h₂ (k : Fin n) : Le
        (∑ j, (minorAt M i).adjugate k j * w (i.succAbove j)) (minorAt M i).det := by
      simpa only [Function.comp_apply,map_one,mul_one] using
        hm'.adj_bound (w := w ∘ i.succAbove) (fun j ↦ by simpa using hr' j) k
    have h := Le.sum (t := univ) fun k _ ↦
      ((h₁ k).mul_left (hm.off i _ (Fin.ne_succAbove i k))).add
        ((h₂ k).mul_left two_nonneg)
    apply ((loss_step_sum hs hm ho hw i).trans h).trans
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (∑ k, -M i (i.succAbove k) * (C (2 * (n:ℝ)) * adjMass (minorAt M i) k)) +
        (n : MvPolynomial I ℝ) * (2 * (minorAt M i).det) =
        C (2 * (n:ℝ)) * adjMass M i := by
      rw [adjMass_step, mul_add, mul_sum]
      simp_rw [mul_left_comm (C (2 * (n:ℝ))) (-M i _)]
      rw [map_mul, map_ofNat, map_natCast]
      ring
    rw [he]
    exact Le.real_mul (by push_cast; linarith) (ColumnPoly.Nonneg.sum fun j _ ↦ hm.adj_nonneg i j)

/-- Combine the crossed-pairing bound with the exact signed sum. -/
theorem constrainedAdj_bound {K M : EdgeMat I n}
    (hs : SignsAfterDeletion K M) (hm : HasBarrier M (fun _ ↦ 1))
    (ho : ∀ i j, i ≠ j → AbsLe (-K i j) (-M i j)) (i : Fin n) :
    Le (∑ j, absCoeff (constrainedAdj K i j) * (∑ k, M j k))
      (constrainedDet M + C (n:ℝ) * adjMass M i) := by
  have hw (j) : Nonneg (∑ k, M j k) := by simpa using hm.row j
  have h := pairingLoss_bound hs hm ho hw (fun j ↦ Le.refl _) i
  simp only [pairingLoss, sub_mul, sum_sub_distrib, constrainedAdj_rowsum] at h
  have he : C (2 * (n:ℝ)) * adjMass M i +
      (constrainedDet M - (Fintype.card (Fin n) : MvPolynomial I ℝ) * ∑ j, M.adjugate i j) =
      constrainedDet M + C (n:ℝ) * adjMass M i := by
    rw [Fintype.card_fin]; unfold adjMass; rw [map_mul, map_ofNat, map_natCast]; ring
  intro d
  rw [← he]
  have h' := h d
  rw [coeff_sub] at h'
  simpa using sub_le_iff_le_add.mp h'

end NHBandPoisson.RevisedRing
