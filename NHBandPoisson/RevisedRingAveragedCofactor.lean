module

public import NHBandPoisson.RevisedRingBarrier

/-! Appendix C.6. Both coefficient bounds on the periodic matrices and
their combination with endpoint averaging on the transverse table sum. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [Fintype I] [DecidableEq I]
    {P : I → I → Prop} [DecidableRel P] {a t : I → ℕ} {m : ℝ}

theorem tableFunctional_widen {f : MvPolynomial I ℝ} (hf : Nonneg f)
    {u v : I → ℝ} (h : ∀ i, u i ≤ v i) :
    tableFunctional P a t m u f ≤ tableFunctional P a t m v f := by
  rw [f.as_sum, map_sum, map_sum]
  refine sum_le_sum fun d _ ↦ ?_
  rw [tableFunctional_monomial, tableFunctional_monomial]
  apply mul_le_mul_of_nonneg_left _ (hf d)
  unfold tableMass
  split
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (tableWeight_pos _).le)
    intro B hb
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,fun i j hij ↦ (hc i j hij).trans (h j)⟩
  · exact le_rfl

variable {n : ℕ} [NeZero n] {B : Fin n → Block} {c D η L : ℝ} {S u : Fin n → ℝ}

def signPrice (c D : ℝ) := chainPrice (D/(D+c))

theorem ring_sign_comparison (hc : 0 < c) (hD : 0 < D) (hS : ∀ i, 0 ≤ S i)
    (hB : ∀ i, Margins (B i) c D) :
    Le (constrainedDet (ringMatrix (weightedVar S) (Block.zForm ∘ B)))
      (C (signPrice c D) * constrainedDet (ringMatrix (weightedVar S) B)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply ringMatrix_compare (by positivity : 0 < D/(D+c))
      ((div_lt_one (by positivity)).mpr (by linarith)) _ _ hS
    exact fun i ↦ (hB i).regular hc hD

theorem ring_H_nonneg (hn : 1 < n) (hc : 0 < c) (hD : 0 < D)
    (hS : ∀ i, 0 ≤ S i) (hB : ∀ i, Margins (B i) c D) :
    Nonneg (constrainedDet (ringMatrix (weightedVar S) B)) := by
  have hρ : D/(D+c) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp : 0 < signPrice c D := by
    have hm := sub_pos.mpr hρ
    unfold signPrice chainPrice
    positivity
  have hM := ringMatrix_barrier hn hc.le hS hB
  have h₁ := ring_sign_comparison hc hD hS hB
  rw [constrainedDet_eq] at h₁
  have h₂ := (ColumnPoly.Nonneg.sum fun i _ ↦
    ColumnPoly.Nonneg.sum fun j _ ↦ hM.adj_nonneg i j).mono h₁
  rw [mul_comm] at h₂
  exact ColumnPoly.Nonneg.of_mul_const h₂ hp

/-- The second inequality in (C.10) with explicit constants. -/
theorem ring_cofactor_compare (hn : 1 < n) (hc : 0 < c) (hD : 0 < D)
    (hS : ∀ i, 0 ≤ S i) (hB : ∀ i, Margins (B i) c D) :
    let K := ringMatrix (weightedVar S) B
    let M := ringMatrix (weightedVar S) (Block.zForm ∘ B)
    Le (C (c^2) * cofactorSum K (edgeVar S))
      (C (2*D*signPrice c D) * (constrainedDet K * ∑ i, weightedVar S i) +
      C ((n:ℝ)^2) * M.det) := by
  let K := ringMatrix (weightedVar S) B
  let M := ringMatrix (weightedVar S) (Block.zForm ∘ B)
  have hs : SignsAfterDeletion K M := by
    cases n with
    | zero => omega
    | succ n => exact ringMatrix_delete_signs _ _
  have hu := Le.sum (t := univ) fun i _ ↦ (ringMatrix_rows hn hS hB i).2
  rw [← mul_sum, edgeVar_sum] at hu
  have h := cofactorSum_bound hs (ringMatrix_barrier hn hc.le hS hB)
    (ringMatrix_symm hn _ _) (ringMatrix_off (weightedVar_pos hS) B)
    (edgeVar_pos hS) hc.le (fun i ↦ (ringMatrix_rows hn hS hB i).1) hu
    (ring_sign_comparison hc hD hS hB)
  apply h.trans
  refine Le.add ?_ (Le.refl _)
  rw [map_mul, map_mul]
  intro d
  exact le_of_eq (congrArg (fun x : MvPolynomial (Fin n) ℝ ↦ x.coeff d) (by ring))

/-- The full cofactor estimate on the first enlarged table cutoff.
The marked contribution on the right is evaluated on the next cutoff. -/
theorem ring_cofactor_average (a t : Fin n → ℕ) (hn : 1 < n)
    (hc : 0 < c) (hD : 0 < D) (hS : ∀ i, 0 ≤ S i) (hB : ∀ i, Margins (B i) c D)
    (hη : 0 < η) (hL : 0 ≤ L) (hsize : η⁻¹ ≤ (n:ℝ)) (hm : ∀ i, u i < m)
    (hr : ∀ i, S i * (m+u i+1) ≤ (1+L*η) * S (i+1) * (m-u i)) :
    let K := ringMatrix (weightedVar S) B
    c^2 * tableFunctional Adjacent a t m u (cofactorSum K (edgeVar S)) ≤
      (2*D*signPrice c D) * (1+Real.exp L*η*n) *
        tableFunctional Adjacent a t m (fun i ↦ u i + 1) (constrainedDet K * ∑ i, weightedVar S i) := by
  have hM := ringMatrix_barrier hn hc.le hS hB
  have hH := ring_sign_comparison hc hD hS hB
  rw [constrainedDet_eq] at hH
  have hd := tableFunctional_det_bound a t hη hL hD.le hsize hS hm hr hM
    (fun i ↦ (ringMatrix_rows hn hS hB i).2) hH
  have hf := tableFunctional_mono (P := Adjacent) (a := a) (t := t) (m := m) (w := u)
    (ring_cofactor_compare hn hc hD hS hB)
  simp only [map_add, functional_C_mul] at hf
  have hw := tableFunctional_widen (P := Adjacent) (a := a) (t := t) (m := m)
    ((ring_H_nonneg hn hc hD hS hB).mul
      (ColumnPoly.Nonneg.sum (t := univ) fun i _ ↦ weightedVar_pos hS i))
    (u := u) (v := fun i ↦ u i + 1) (fun i ↦ by linarith)
  have hp : 0 ≤ 2*D*signPrice c D := mul_nonneg (by positivity) (sq_nonneg _)
  rw [sq (n:ℝ), mul_assoc (n:ℝ)] at hf
  exact (hf.trans (add_le_add (mul_le_mul_of_nonneg_left hw hp)
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)))).trans_eq (by ring)

end NHBandPoisson.RevisedRing
