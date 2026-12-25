module

public import NHBandPoisson.RevisedOpenHermitian

/-! Local incidence vectors for the two outward neighbors at an open
vertex. Their signs are fixed by the common forward orientation. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedRing
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {μ : Fin (n+1) → ℝ}

theorem left_mass (hμ : ∀ i, 0 < μ i) (e : Fin n) :
    openPathMaskedShare (openPathMassLogIncrements μ) e.succ 0 =
      μ e.castSucc / openPathMassNeighborhood μ e.succ := by
  unfold openPathMaskedShare maskedLocalShare
  rw [sum_maskedShareNumerator_openPath,openPathVertexRatio_eq_massNeighborhood μ hμ]
  have h : (0:Fin 3) ∈ openPathSlots e.succ := by simp [openPathSlots]
  rw [maskedShareNumerator,ite_eq_left h,openPathIncidentLog_succ]
  simp [shareNumerator,openPathMassLogIncrements,neg_sub,Real.exp_sub,Real.exp_log (hμ _),
    div_div_div_cancel_right₀ (hμ e.succ).ne']

structure Model (f : Fiber n) : Prop extends RowData f where
  left : ∀ e : Fin n, f.p e.succ = f.μ e.castSucc / f.S e.succ
  positive : ∀ i, 0≤f.p i ∧ 0≤f.s i ∧ f.p i + f.s i ≤ 1
  radius : 0≤f.q

theorem physical_model {W : ℕ} {ω : Position n} {χ : ℝ → Table (Fin (n+1)) → ℝ}
    {u : Fin (n+1) → ℝ} (hμ : ∀ i,0<ω.2.1 i) :
    Model (physical W χ u ω) := by
  refine ⟨physical_rows hμ,left_mass hμ,?_,sq_nonneg _⟩
  intro i
  have hp (j : Fin 3) : 0≤openPathMaskedShare (openPathMassLogIncrements ω.2.1) i j :=
    maskedLocalShare_nonneg _ _ _ _
  have he := sum_openPathMaskedShare (openPathMassLogIncrements ω.2.1) i
  rw [Fin.sum_univ_three] at he
  exact ⟨hp 0,hp 2,show openPathMaskedShare (openPathMassLogIncrements ω.2.1) i 0 +
    openPathMaskedShare (openPathMassLogIncrements ω.2.1) i 2 ≤ 1 by linarith [hp 1]⟩

theorem Model.b_nonneg {f : Fiber n} (h : Model f) (k : Fin (n+1)) : 0≤f.b k := by
  unfold Fiber.b beta Fiber.t
  rw [h.center]
  have := h.pos k
  have := h.toRowData.S_pos k
  positivity

def leftEdge (k : Fin (n+1)) (e : Fin n) : ℝ := if k=e.succ then 1 else 0
def rightEdge (k : Fin (n+1)) (e : Fin n) : ℝ := if k=e.castSucc then 1 else 0

theorem entry_axes (B : Block) (k : Fin (n+1)) (e d : Fin n) :
    B.entry k (center e) (center d)=
      B.a*leftEdge k e*leftEdge k d+B.b*(leftEdge k e*rightEdge k d+rightEdge k e*leftEdge k d)+
      B.c*rightEdge k e*rightEdge k d := by
  have hl (j : Fin n) : center j=k.castSucc ↔ k=j.succ := by
    simp [center,Fin.ext_iff,eq_comm]
  have hr (j : Fin n) : center j=k.succ ↔ k=j.castSucc := by
    simp [center,Fin.ext_iff,eq_comm]
  have hne (j : Fin n) : j.succ ≠ j.castSucc := j.castSucc_lt_succ.ne'
  simp only [Block.entry,hl,hr,leftEdge,rightEdge]
  split_ifs <;> first | ring1 | (exfalso; grind)

def mask (A : Finset (Fin (n+1))) (k : Fin (n+1)) : ℝ := if k∈A then 1 else 0

theorem mixed_axes {f : Fiber n} (h : Model f)
    (A : Finset (Fin (n+1))) (k : Fin (n+1)) (e : Fin n) :
    f.localMixed A k e=f.S k*f.b k*mask A k*(-f.p k*leftEdge k e+f.s k*rightEdge k e) := by
  have he := e.castSucc_lt_succ.ne
  have hs := (h.toRowData.S_pos k).ne'
  by_cases hl : k=e.succ
  · subst k
    rw [h.left]
    by_cases hm : e.succ∈A <;>
      simp [Fiber.localMixed,mask,hm,leftEdge,rightEdge,he.symm]
    field_simp
  by_cases hr : k=e.castSucc
  · subst k
    rw [h.right]
    by_cases hm : e.castSucc∈A <;>
      simp [Fiber.localMixed,mask,hm,leftEdge,rightEdge,he]
    field_simp
  simp [Fiber.localMixed,mask,leftEdge,rightEdge,hl,hr]

end NHBandPoisson.RevisedOpen
