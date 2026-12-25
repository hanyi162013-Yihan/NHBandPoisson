module

public import NHBandPoisson.RealGaussianQuadratureReciprocal

/-! The normalized nodal polynomial uniquely minimizes the
reciprocal weighted squared error among polynomials of its degree. -/

@[expose] public noncomputable section

open Function Polynomial Set

namespace NHBandPoisson.RealPositiveGaussianQuadrature

theorem nodal_orthogonal {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) {r : ℝ[X]} (hr : r.degree < (d:WithBot ℕ)) :
    L (Q.nodal*r) = 0 := by
  by_cases hr₀ : r = 0
  · rw [hr₀,mul_zero,map_zero]
  have h : (Q.nodal*r).degree < ((2*d:ℕ):WithBot ℕ) := by
    have hrd := (natDegree_lt_iff_degree_lt hr₀).mpr hr
    have hp := Q.monic_nodal.ne_zero
    rw [degree_eq_natDegree (mul_ne_zero hp hr₀),natDegree_mul hp hr₀,Q.natDegree_nodal]
    have hlt : d+r.natDegree < 2*d := by omega
    exact WithBot.coe_lt_coe.mpr hlt
  rw [Q.exactness _ h]
  exact Finset.sum_eq_zero fun t ht ↦ by
    rw [eval_mul,Q.eval_nodal_at_node ht,zero_mul,mul_zero]

def normalizedNodal {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) (z : ℝ) : ℝ[X] :=
  Polynomial.C (Q.nodal.eval z)⁻¹*Q.nodal

theorem natDegree_normalizedNodal {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) {z : ℝ} (hz : z ≤ a) :
    (Q.normalizedNodal z).natDegree = d := by
  rw [normalizedNodal,natDegree_C_mul (inv_ne_zero (Q.eval_nodal_ne_zero_of_le_left hz)),Q.natDegree_nodal]

theorem eval_normalizedNodal_at_argument {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) {z : ℝ} (hz : z ≤ a) :
    (Q.normalizedNodal z).eval z = 1 := by
  rw [normalizedNodal,eval_mul,eval_C,inv_mul_cancel₀ (Q.eval_nodal_ne_zero_of_le_left hz)]

set_option maxHeartbeats 3900000 in
theorem reciprocal_defect_eq_normalizedNodal_square {x w : ℕ → ℝ} {a b z : ℝ}
    (hx : ∀ k, x k ∈ Ioo a b) (hw : Summable w) {d : ℕ} (hd : 0 < d)
    (Q : RealPositiveGaussianQuadrature (weightedPolynomialMoment
      (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw) a b d)
    (hz : z ≤ a) (hS : Summable (fun k ↦ w k/(x k-z))) :
    ((∑' k, w k/(x k-z))-(∑ t ∈ Q.nodes, Q.weight t/(t-z))) =
      ∑' k, w k/(x k-z)*((Q.normalizedNodal z).eval (x k))^2 := by
  rw [(summable_and_reciprocal_defect_eq hx hw hd Q hz hS).2]
  apply tsum_congr
  intro k
  rw [normalizedNodal,eval_mul,eval_C,mul_pow,inv_pow]
  field_simp [Q.eval_nodal_ne_zero_of_le_left hz,sub_ne_zero.mpr (hz.trans_lt (hx k).1).ne']

set_option maxHeartbeats 4100000 in
theorem normalized_nodal_minimizes_reciprocal_square {x w : ℕ → ℝ} {a b z : ℝ}
    (hx : ∀ k, x k ∈ Ioo a b) (hw : Summable w) (hw₀ : ∀ k, 0 < w k) (hInj : Injective x)
    {d : ℕ} (hd : 0 < d)
    (Q : RealPositiveGaussianQuadrature (weightedPolynomialMoment
      (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw) a b d)
    (hz : z ≤ a) (hS : Summable (fun k ↦ w k/(x k-z)))
    {F : ℝ[X]} (hDegree : F.natDegree ≤ d) (hF : F.eval z = 1) :
    let E (p : ℝ[X]) := ∑' k, w k/(x k-z)*(p.eval (x k))^2
    let P := Q.normalizedNodal z
    E P ≤ E F ∧ (F ≠ P → E P < E F) := by
  intro E P
  let L := weightedPolynomialMoment (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw
  let R := F-P
  let r := R /ₘ (X-C z)
  have hC (k : ℕ) : 0 < x k-z := sub_pos.mpr (hz.trans_lt (hx k).1)
  have hx' (k : ℕ) : x k ∈ Icc a b := ⟨(hx k).1.le,(hx k).2.le⟩
  have hRz : R.eval z = 0 := by
    unfold R
    rw [eval_sub,hF,Q.eval_normalizedNodal_at_argument hz,sub_self]
  have hR : (X-C z)*r = R := by
    have h := modByMonic_add_div R (X-C z)
    rw [modByMonic_X_sub_C_eq_C_eval,hRz,C_0,zero_add] at h
    exact h
  have hRd : R.natDegree ≤ d := by
    simpa only [max_self] using natDegree_sub_le_of_le hDegree (Q.natDegree_normalizedNodal hz).le
  have hSmall : r.natDegree < d := by
    unfold r
    rw [natDegree_divByMonic R (monic_X_sub_C _),natDegree_X_sub_C]
    omega
  have hD : r.degree < (d:WithBot ℕ) := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hSmall)
  have hOrth : L (P*r) = 0 := by
    unfold P normalizedNodal
    rw [mul_assoc,← smul_eq_C_mul,map_smul,Q.nodal_orthogonal hD,smul_zero]
  let S (p : ℝ[X]) (k : ℕ) := w k/(x k-z)*(p.eval (x k))^2
  have hE (p : ℝ[X]) : Summable (S p) := by
    have h := summable_weighted_polynomial_eval hx' hS (p^2)
    simpa only [eval_pow,S] using h
  have hSP (p : ℝ[X]) (k : ℕ) : 0 ≤ S p k :=
    mul_nonneg (div_nonneg (hw₀ k).le (hC k).le) (sq_nonneg _)
  let M (k : ℕ) := w k*(P*r).eval (x k)
  have hSM : Summable M := summable_weighted_polynomial_eval hx' hw (P*r)
  have hM : ∑' k, M k = 0 := hOrth
  have hSplit (k : ℕ) : S F k = S P k+(S R k+2*M k) := by
    have he := congrArg (Polynomial.eval (x k)) hR
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    have he' : F.eval (x k) = P.eval (x k)+R.eval (x k) := by unfold R; rw [eval_sub]; ring
    rw [show S F k = w k/(x k-z)*(F.eval (x k))^2 from rfl,he']
    unfold S M
    rw [eval_mul]
    have hCross : w k/(x k-z)*(P.eval (x k)*R.eval (x k)) =
        w k*(P.eval (x k)*r.eval (x k)) := by
      rw [← he]
      field_simp [(hC k).ne']
    linarith only [hCross,show w k/(x k-z)*(P.eval (x k)+R.eval (x k))^2 =
      w k/(x k-z)*(P.eval (x k))^2+w k/(x k-z)*(R.eval (x k))^2+
          2*(w k/(x k-z)*(P.eval (x k)*R.eval (x k))) by ring]
  have hValue : E F = E P+E R := by
    change (∑' k, S F k) = (∑' k, S P k)+∑' k, S R k
    simp_rw [hSplit]
    rw [(hE P).tsum_add ((hE R).add (hSM.mul_left 2)),(hE R).tsum_add (hSM.mul_left 2),
      tsum_mul_left,hM,mul_zero,add_zero]
  rw [hValue]
  refine ⟨le_add_of_nonneg_right (tsum_nonneg (hSP R)),fun hne ↦ ?_⟩
  obtain ⟨k,hk⟩ := exists_polynomial_eval_ne_zero_of_injective hInj (sub_ne_zero.mpr hne)
  exact lt_add_of_pos_right _ ((hE R).tsum_pos (hSP R) k
    (mul_pos (div_pos (hw₀ k) (hC k)) (sq_pos_of_ne_zero hk)))

theorem reciprocal_defect_lt_of_order_lt {x w : ℕ → ℝ} {a b z : ℝ}
    (hx : ∀ k, x k ∈ Ioo a b) (hw : Summable w) (hw₀ : ∀ k, 0 < w k) (hInj : Injective x)
    {d e : ℕ} (hd : 0 < d) (hde : d < e)
    (Q : RealPositiveGaussianQuadrature (weightedPolynomialMoment
      (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw) a b d)
    (R : RealPositiveGaussianQuadrature (weightedPolynomialMoment
      (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw) a b e)
    (hz : z ≤ a) (hS : Summable (fun k ↦ w k/(x k-z))) :
    ((∑' k, w k/(x k-z))-(∑ t ∈ R.nodes, R.weight t/(t-z))) <
      ((∑' k, w k/(x k-z))-(∑ t ∈ Q.nodes, Q.weight t/(t-z))) := by
  have he := hd.trans hde
  rw [reciprocal_defect_eq_normalizedNodal_square hx hw he R hz hS,
    reciprocal_defect_eq_normalizedNodal_square hx hw hd Q hz hS]
  have hD : (Q.normalizedNodal z).natDegree ≤ e := (Q.natDegree_normalizedNodal hz).le.trans hde.le
  refine (normalized_nodal_minimizes_reciprocal_square hx hw hw₀ hInj he R hz hS hD
    (Q.eval_normalizedNodal_at_argument hz)).2 ?_
  intro h
  have heq := congrArg Polynomial.natDegree h
  rw [Q.natDegree_normalizedNodal hz,R.natDegree_normalizedNodal hz] at heq
  exact hde.ne heq

end NHBandPoisson.RealPositiveGaussianQuadrature
