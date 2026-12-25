module

public import NHBandPoisson.RealGaussianQuadratureReciprocalMinimum

/-! Positive definiteness makes the monic nodal polynomial unique. -/

@[expose] public noncomputable section

open Polynomial

namespace NHBandPoisson.RealPositiveGaussianQuadrature

theorem nodal_eq_of_monic_orthogonal {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (hd : 0 < d) (Q : RealPositiveGaussianQuadrature L a b d)
    (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) {p : ℝ[X]}
    (hp : p.Monic) (hpd : p.natDegree = d)
    (hP : ∀ r : ℝ[X], r.degree < (d:WithBot ℕ) → L (p*r) = 0) :
    Q.nodal = p := by
  let r := Q.nodal-p
  have hQ : IsMonicOfDegree Q.nodal d := ⟨Q.natDegree_nodal,Q.monic_nodal⟩
  have hp' : IsMonicOfDegree p d := ⟨hpd,hp⟩
  have hr : r.natDegree < d := hQ.natDegree_sub_lt hd.ne' hp'
  have hr' : r.degree < (d:WithBot ℕ) := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hr)
  have he : L (r*r) = 0 := by
    change L ((Q.nodal-p)*r) = _
    rw [sub_mul,map_sub,Q.nodal_orthogonal hr',hP r hr',sub_self]
  exact sub_eq_zero.mp (by by_contra h; exact (hL r h).ne' he)

theorem mem_nodes_iff_eval_nodal_eq_zero {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) (t : ℝ) :
    t ∈ Q.nodes ↔ Q.nodal.eval t = 0 := by
  refine ⟨Q.eval_nodal_at_node,fun h ↦ ?_⟩
  by_contra ht
  exact (Lagrange.eval_nodal_not_at_node (v:=id) fun x hx ↦ by
    intro he
    exact ht (he ▸ hx)) h

end NHBandPoisson.RealPositiveGaussianQuadrature
