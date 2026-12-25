module

public import NHBandPoisson.RealPositiveGaussianQuadrature

/-! At any point below the support, polynomial division gives an exact
nonnegative reciprocal quadrature defect. The support may approach that
point if the reciprocal is summable. -/

@[expose] public noncomputable section

open Function Polynomial Set

namespace NHBandPoisson.RealPositiveGaussianQuadrature

theorem eval_nodal_ne_zero_of_le_left {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) {z : ℝ} (hz : z ≤ a) :
    Q.nodal.eval z ≠ 0 :=
  Lagrange.eval_nodal_not_at_node (v:=id) fun x hx ↦ (hz.trans_lt (Q.nodes_mem x hx).1).ne

theorem exists_reciprocal_interpolation_polynomial {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) (hd : 0 < d) {z : ℝ} (hz : z ≤ a) :
    ∃ r : ℝ[X], r.degree < (2*d : ℕ) ∧
      ∀ t, (t-z)*r.eval t = 1-(Q.nodal.eval t)^2/(Q.nodal.eval z)^2 := by
  let p := Q.nodal
  let v := (p.eval z)^2
  let g : ℝ[X] := 1-C v⁻¹*(p*p)
  let r := g /ₘ (X-C z)
  have hv : v ≠ 0 := pow_ne_zero _ (Q.eval_nodal_ne_zero_of_le_left hz)
  have hg (x : ℝ) : g.eval x = 1-(p.eval x)^2/v := by
    unfold g
    simp only [eval_sub,eval_one,eval_mul,eval_C]
    rw [pow_two]
    ring
  have hG : g.eval z = 0 := by rw [hg,← show v = (p.eval z)^2 from rfl,div_self hv,sub_self]
  have hEq : (X-C z)*r = g := by
    have he := modByMonic_add_div g (X-C z)
    rw [modByMonic_X_sub_C_eq_C_eval,hG,C_0,zero_add] at he
    exact he
  have hdg : g.natDegree ≤ 2*d := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_))
    change (Q.nodal*Q.nodal).natDegree ≤ _
    rw [natDegree_mul Q.monic_nodal.ne_zero Q.monic_nodal.ne_zero,Q.natDegree_nodal,two_mul]
  refine ⟨r,degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_),fun t ↦ ?_⟩
  · change (g /ₘ (X-C z)).natDegree < 2*d
    rw [natDegree_divByMonic g (monic_X_sub_C _),natDegree_X_sub_C]
    omega
  · have h := congrArg (Polynomial.eval t) hEq
    rw [eval_mul,eval_sub,eval_X,eval_C,hg] at h
    exact h

set_option maxHeartbeats 3100000 in
theorem summable_and_reciprocal_defect_eq {x w : ℕ → ℝ} {a b z : ℝ}
    (hx : ∀ k, x k ∈ Ioo a b) (hw : Summable w)
    {d : ℕ} (hd : 0 < d)
    (Q : RealPositiveGaussianQuadrature (weightedPolynomialMoment
      (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw) a b d)
    (hz : z ≤ a) (hS : Summable (fun k ↦ w k/(x k-z))) :
    let F (k : ℕ) := w k*(Q.nodal.eval (x k))^2/((Q.nodal.eval z)^2*(x k-z))
    Summable F ∧
      ((∑' k, w k/(x k-z))-(∑ t ∈ Q.nodes, Q.weight t/(t-z))) = ∑' k, F k := by
  intro F
  obtain ⟨r,hr,he⟩ := Q.exists_reciprocal_interpolation_polynomial hd hz
  let v := (Q.nodal.eval z)^2
  have hv : v ≠ 0 := pow_ne_zero _ (Q.eval_nodal_ne_zero_of_le_left hz)
  have hP (t : ℝ) (ht : z < t) : r.eval t = (1-(Q.nodal.eval t)^2/v)/(t-z) := by
    apply (eq_div_iff (sub_ne_zero.mpr ht.ne')).mpr
    rw [mul_comm,he]
  have hQ (t : ℝ) (ht : t ∈ Q.nodes) : r.eval t = (t-z)⁻¹ := by
    rw [hP t (hz.trans_lt (Q.nodes_mem t ht).1),Q.eval_nodal_at_node ht,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div,sub_zero,one_div]
  have hT (k : ℕ) : w k/(x k-z)-w k*r.eval (x k) = F k := by
    have ht := hz.trans_lt (hx k).1
    rw [hP (x k) ht]
    change w k/(x k-z)-w k*((1-(Q.nodal.eval (x k))^2/v)/(x k-z)) =
      w k*(Q.nodal.eval (x k))^2/(v*(x k-z))
    field_simp [hv,sub_ne_zero.mpr ht.ne'] <;> ring
  have hI : Summable (fun k ↦ w k*r.eval (x k)) :=
    summable_weighted_polynomial_eval (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw r
  refine ⟨(hS.sub hI).congr hT,?_⟩
  have hL := Q.exactness r hr
  change (∑' k, w k*r.eval (x k)) = _ at hL
  have hW : (∑ t ∈ Q.nodes, Q.weight t*r.eval t) = ∑ t ∈ Q.nodes, Q.weight t/(t-z) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [hQ t ht,div_eq_mul_inv]
  rw [hW] at hL
  rw [← hL,← hS.tsum_sub hI]
  exact tsum_congr hT

end NHBandPoisson.RealPositiveGaussianQuadrature
