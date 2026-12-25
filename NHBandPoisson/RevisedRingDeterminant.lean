module

public import NHBandPoisson.RevisedRingFunctional

/-! Appendix C.6, Step 3. At fixed forced counts, compare the determinant
on the first enlarged cutoff to the marked integral on the next cutoff. -/

@[expose] public noncomputable section

open Finset MvPolynomial Matrix
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {I : Type*}

theorem functional_C_mul (L : MvPolynomial I ℝ →ₗ[ℝ] ℝ) (x : ℝ) (f : MvPolynomial I ℝ) :
    L (C x * f) = x * L f := by
  rw [C_mul', map_smul, smul_eq_mul]

variable {n : ℕ} [NeZero n] {η K B D m : ℝ} {S u : Fin n → ℝ}

def edgeVar (S : Fin n → ℝ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  weightedVar S j + weightedVar S (j+1)

theorem tableFunctional_edge_average (a t : Fin n → ℕ) (j : Fin n)
    (hη : 0 < η) (hK : 0 ≤ K) (hB : 0 ≤ B) (hn : η⁻¹ ≤ (n:ℝ))
    (hS : ∀ i, 0 ≤ S i) (hm : ∀ i, u i < m)
    (hr : ∀ i, S i * (m+u i+1) ≤ (1+K*η) * S (i+1) * (m-u i))
    {f : MvPolynomial (Fin n) ℝ} (hf : ColumnPoly.Nonneg f) :
    tableFunctional Adjacent a t m u (f * (C B * edgeVar S j)) ≤
      (2*B*η*Real.exp K) * tableFunctional Adjacent a t m (fun x ↦ u x + 1)
        (f * ∑ v, weightedVar S v) := by
  rw [mul_left_comm, functional_C_mul, edgeVar, mul_add, map_add]
  have h := add_le_add (tableFunctional_average a t j hη hK hn hS hm hr hf)
    (tableFunctional_average a t (j+1) hη hK hn hS hm hr hf)
  exact (mul_le_mul_of_nonneg_left h hB).trans_eq (by ring)

/-- The n in the left hand side comes from summing the adjugate identity
over all rows. It leaves a single factor of n for the second pairing in (C.10). -/
theorem tableFunctional_det_bound (a t : Fin n → ℕ)
    (hη : 0 < η) (hK : 0 ≤ K) (hB : 0 ≤ B) (hn : η⁻¹ ≤ (n:ℝ))
    (hS : ∀ i, 0 ≤ S i) (hm : ∀ i, u i < m)
    (hr : ∀ i, S i * (m+u i+1) ≤ (1+K*η) * S (i+1) * (m-u i))
    {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ)} {H : MvPolynomial (Fin n) ℝ}
    (hM : ColumnPoly.HasBarrier M (fun _ ↦ 1))
    (hu : ∀ i, ColumnPoly.Le (∑ j, M i j) (C B * edgeVar S i))
    (hH : ColumnPoly.Le (∑ i, ∑ j, M.adjugate i j) (C D * H)) :
    (n:ℝ) * tableFunctional Adjacent a t m u M.det ≤
      (2*B*D*Real.exp K) * η * tableFunctional Adjacent a t m (fun x ↦ u x + 1)
        (H * ∑ v, weightedVar S v) := by
  let F := tableFunctional Adjacent a t m u
  let G := tableFunctional Adjacent a t m (fun x ↦ u x + 1)
  let W := ∑ v, weightedVar S v
  let T := 2*B*η*Real.exp K
  have hW : ColumnPoly.Nonneg W :=
    ColumnPoly.Nonneg.sum fun v _ ↦ (ColumnPoly.Nonneg.const (hS v)).mul (ColumnPoly.Nonneg.var v)
  have ht : 0 ≤ T := by unfold T; positivity
  have hrow (i : Fin n) :
      F M.det ≤ T * G ((∑ j, M.adjugate i j) * W) := by
    have hrow := hM.adj_lower (w := fun j ↦ C B * edgeVar S j)
      (fun k ↦ by simpa using hu k) i
    simp only [map_one, mul_one] at hrow
    apply (tableFunctional_mono (P := Adjacent) (a := a) (t := t) (m := m) (w := u) hrow).trans
    rw [map_sum, sum_mul, map_sum, mul_sum]
    exact sum_le_sum fun j _ ↦ tableFunctional_edge_average a t j hη hK hB hn hS hm hr
      (hM.adj_nonneg i j)
  have hsum := sum_le_sum (s := univ) (fun i _ ↦ hrow i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← map_sum,
    ← sum_mul] at hsum
  have hg := tableFunctional_mono (P := Adjacent) (a := a) (t := t) (m := m)
    (w := fun x ↦ u x + 1) (hH.mul_right hW)
  rw [mul_assoc, functional_C_mul] at hg
  apply (hsum.trans (mul_le_mul_of_nonneg_left hg ht)).trans_eq
  unfold W T
  ring

end NHBandPoisson.RevisedRing
