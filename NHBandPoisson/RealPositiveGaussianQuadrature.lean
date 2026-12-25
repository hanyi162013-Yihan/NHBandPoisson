module

public import NHBandPoisson.RealOrthogonalPolynomialRoots
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Positive quadrature of degree 2d−1 comes from the roots of a
degree d orthogonal polynomial and the Lagrange interpolation weights. -/

@[expose] public noncomputable section

open Function Polynomial Set

namespace NHBandPoisson

structure RealPositiveGaussianQuadrature (L : ℝ[X] →ₗ[ℝ] ℝ) (a b : ℝ) (d : ℕ) where
  nodes : Finset ℝ
  nodes_card : nodes.card = d
  nodes_mem : ∀ x ∈ nodes, x ∈ Ioo a b
  weight : ℝ → ℝ
  weight_pos : ∀ x ∈ nodes, 0 < weight x
  exactness : ∀ f : ℝ[X], f.degree < (2*d : ℕ) →
    L f = ∑ x ∈ nodes, weight x*f.eval x

set_option maxHeartbeats 3200000 in
theorem nonempty_realPositiveGaussianQuadrature {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} (hab : a < b)
    (hL : ∀ f : ℝ[X], f ≠ 0 → (∀ x ∈ Ioo a b, 0 ≤ f.eval x) → 0 < L f)
    {d : ℕ} (hd : 0 < d) : Nonempty (RealPositiveGaussianQuadrature L a b d) := by
  classical
  have hDef (f : ℝ[X]) (hf : f ≠ 0) : 0 < L (f*f) :=
    hL (f*f) (mul_ne_zero hf hf) fun t _ ↦ by rw [eval_mul]; exact mul_self_nonneg _
  obtain ⟨p,hp,hpd,hOrth⟩ := exists_monic_polynomial_orthogonal_to_lower_degrees L hDef d
  obtain ⟨S,hS,hMem,hP⟩ := exists_simple_interior_roots_of_orthogonal_polynomial hab L hL hp
    (fun q hq ↦ hOrth q (hpd ▸ hq))
  have hSd : S.card = d := hS.trans hpd
  have hP' : p = Lagrange.nodal S id := hP
  have hRoot (x : ℝ) (hx : x ∈ S) : p.eval x = 0 := by
    rw [hP']
    exact Lagrange.eval_nodal_at_node (v:=id) hx
  have hInj : Set.InjOn (id : ℝ → ℝ) (S : Set ℝ) := fun _ _ _ _ h ↦ h
  let B := Lagrange.basis S (id : ℝ → ℝ)
  let w (x : ℝ) := L (B x)
  have hExact (f : ℝ[X]) (hf : f.degree < (2*d : ℕ)) :
      L f = ∑ x ∈ S, w x*f.eval x := by
    let q := f /ₘ p
    let r := f %ₘ p
    have he : r+p*q = f := modByMonic_add_div f p
    have hqd : q.degree < d := by
      by_cases hz : q = 0
      · simp [hz]
      have hf₀ : f ≠ 0 := fun h ↦ hz (by simp [q,h])
      have hnd := (natDegree_lt_iff_degree_lt hf₀).mpr hf
      apply (natDegree_lt_iff_degree_lt hz).mp
      change (f /ₘ p).natDegree < d
      rw [natDegree_divByMonic f hp,hpd]
      omega
    have hrd : r.degree < S.card := by
      have h := degree_modByMonic_lt f hp
      rw [degree_eq_natDegree hp.ne_zero,hpd] at h
      simpa only [hSd] using h
    have hEval (x : ℝ) (hx : x ∈ S) : r.eval x = f.eval x := by
      have h := congrArg (Polynomial.eval x) he
      rwa [eval_add,eval_mul,hRoot x hx,zero_mul,add_zero] at h
    have hi : r = Lagrange.interpolate S id (fun x ↦ f.eval x) :=
      Lagrange.eq_interpolate_of_eval_eq (fun x ↦ f.eval x) hInj hrd hEval
    calc
      L f = L r := by rw [← he,map_add,hOrth q hqd,add_zero]
      _ = _ := by
        rw [hi,Lagrange.interpolate_apply,map_sum]
        apply Finset.sum_congr rfl
        intro x _
        change L (C (f.eval x)*B x) = w x*f.eval x
        rw [← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
  have hw (x : ℝ) (hx : x ∈ S) : 0 < w x := by
    have hBS := Lagrange.basis_ne_zero hInj hx
    have hBd : (B x).natDegree = d-1 := by
      rw [Lagrange.natDegree_basis hInj hx,hSd]
    have hBF : (B x*B x).degree < (2*d : ℕ) := by
      apply (natDegree_lt_iff_degree_lt (mul_ne_zero hBS hBS)).mp
      rw [natDegree_mul hBS hBS,hBd]
      omega
    have hs := hExact (B x*B x) hBF
    have ht : (∑ y ∈ S, w y*(B x*B x).eval y) = w x := by
      rw [Finset.sum_eq_single x]
      · rw [eval_mul]
        change w x*((Lagrange.basis S id x).eval (id x)*(Lagrange.basis S id x).eval (id x)) = w x
        rw [Lagrange.eval_basis_self hInj hx,one_mul,mul_one]
      · intro y hy hyx
        rw [eval_mul]
        change w y*((Lagrange.basis S id x).eval (id y)*(Lagrange.basis S id x).eval (id y)) = 0
        rw [Lagrange.eval_basis_of_ne hyx.symm hy,zero_mul,mul_zero]
      · exact fun h ↦ (h hx).elim
    rw [ht] at hs
    exact hs ▸ hDef (B x) hBS
  exact ⟨⟨S,hSd,hMem,w,hw,hExact⟩⟩

namespace RealPositiveGaussianQuadrature

def nodal {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ} (Q : RealPositiveGaussianQuadrature L a b d) : ℝ[X] :=
  Lagrange.nodal Q.nodes id

theorem monic_nodal {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) : Q.nodal.Monic :=
  Lagrange.nodal_monic

theorem natDegree_nodal {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) : Q.nodal.natDegree = d :=
  Lagrange.natDegree_nodal.trans Q.nodes_card

theorem eval_nodal_at_node {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) {x : ℝ} (hx : x ∈ Q.nodes) :
    Q.nodal.eval x = 0 :=
  Lagrange.eval_nodal_at_node (v:=id) hx

theorem moment_defect_eq_square {L : ℝ[X] →ₗ[ℝ] ℝ} {a b : ℝ} {d : ℕ}
    (Q : RealPositiveGaussianQuadrature L a b d) (hd : 0 < d) :
    L (X^(2*d))- (∑ x ∈ Q.nodes, Q.weight x*x^(2*d)) = L (Q.nodal*Q.nodal) := by
  let p := Q.nodal
  have hp : p.Monic := Q.monic_nodal
  have hpd : p.natDegree = d := Q.natDegree_nodal
  have hM : IsMonicOfDegree (X^(2*d) : ℝ[X]) (2*d) := isMonicOfDegree_X_pow ℝ _
  have hpM : IsMonicOfDegree (p*p) (2*d) := by
    exact ⟨by rw [natDegree_mul hp.ne_zero hp.ne_zero,hpd,two_mul],hp.mul hp⟩
  have hdN : (2*d : ℕ) ≠ 0 := by omega
  have hD := hM.natDegree_sub_lt hdN hpM
  have h : (X^(2*d)-p*p).degree < ((2*d : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hD)
  have he := Q.exactness _ h
  rw [map_sub] at he
  have hE (x : ℝ) (hx : x ∈ Q.nodes) : (X^(2*d)-p*p).eval x = x^(2*d) := by
    rw [eval_sub,eval_pow,eval_X,eval_mul,Q.eval_nodal_at_node hx,zero_mul,sub_zero]
  rw [Finset.sum_congr rfl (fun x hx ↦ by rw [hE x hx])] at he
  linarith

end RealPositiveGaussianQuadrature

end NHBandPoisson
