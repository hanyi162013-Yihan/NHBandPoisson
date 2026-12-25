module

public import NHBandPoisson.RevisedOpenOwners

/-! Comparison of the coefficient of a centered mark after changing
the forced counts in S. The local spectral variance stays fixed and
the edge block costs a factor W per occupied slot. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n W : ℕ} {μ : Fin (n+1) → ℝ} {f : Fiber n}

def axis0 (n : ℕ) : Fin (n+1) → ℝ := Fin.cons 1 (fun _ ↦ 0)

def markAxis (f : Fiber n) (b i : Fin (n+1)) :=
  (if i=b then f.S i else 0) • vecMulVec (axis0 n) (axis0 n)

theorem markAxis_pos (h : Model f) (b i : Fin (n+1)) :
    (markAxis f b i).PosSemidef := by
  have hp : (vecMulVec (axis0 n) (axis0 n)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (axis0 n)
  exact hp.smul (by split; exact (h.toRowData.S_pos i).le; exact le_rfl)

theorem markForm_split (h : Model f) (b i : Fin (n+1)) :
    markForm f b i=realForm f ∅ i+markAxis f b i := by
  ext u v
  cases u using Fin.cases <;> cases v using Fin.cases <;>
    simp only [markForm,border,markAxis,Matrix.add_apply,Matrix.of_apply,axis0,
      Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Fin.cons_zero,Fin.cons_succ,
      realForm,spectralBlock,Fiber.edgeEntry,pathBlocks,entry_axes,Fiber.b,mask,
      Real.sq_sqrt h.radius,notMem_empty,ite_false,Pi.zero_apply] <;> ring

theorem markForm_pos (h : Model f) (b i : Fin (n+1)) :
    (markForm f b i).PosSemidef := by
  rw [markForm_split h]
  exact (realForm_pos h ∅ i).add (markAxis_pos h b i)

def countFiber (μ : Fin (n+1) → ℝ) (z : ℂ) (l : Fin (n+1) → Fin W) :=
  raw W (z,μ,fun i ↦ (l i).val)

theorem count_model (hμ : ∀ i,0<μ i) (z : ℂ) (l : Fin (n+1) → Fin W) :
    Model (countFiber μ z l) := by
  unfold countFiber raw
  exact physical_model hμ

variable (hμ : ∀ i,0<μ i) (z : ℂ) (b : Fin (n+1)) (l l' : Fin (n+1) → Fin W)
include hμ

theorem markForm_compare (i : Fin (n+1)) {c : ℝ} (hc : 1≤c)
    (hl : ((W-(l' i).val:ℕ):ℝ)≤c*((W-(l i).val:ℕ):ℝ)) :
    (c • markForm (countFiber μ z l') b i-markForm (countFiber μ z l) b i).PosSemidef := by
  let f := countFiber μ z l
  let g := countFiber μ z l'
  have hf : Model f := count_model hμ z l
  have hg : Model g := count_model hμ z l'
  rw [markForm_split hg,markForm_split hf,smul_add,add_sub_add_comm]
  apply Matrix.PosSemidef.add
  · have hx : 0≤f.x i := by
      rw [hf.center]
      exact div_nonneg (hf.pos i).le (hf.toRowData.S_pos i).le
    have hb : f.b i≤c*g.b i := beta_compare hx (l i).isLt (l' i).isLt hl
    obtain ⟨hp,hs,hps⟩ := hf.positive i
    have he := spectralBlock_compare (Real.sqrt f.q) (mask ∅ i)
      (Fin.cons 0 (leftEdge i)) (Fin.cons 0 (rightEdge i)) (axis0 n) hp hs hps hc hb
    rw [realForm,realForm,smul_comm c,show g.S i=f.S i from rfl,← smul_sub]
    exact he.smul (hf.toRowData.S_pos i).le
  · change (c • markAxis f b i-markAxis f b i).PosSemidef
    simpa only [sub_smul,one_smul] using (markAxis_pos hf b i).smul (sub_nonneg.mpr hc)

theorem mark_cost (S : Finset (Fin (n+1))) (he : ∀ i∉S,l' i=l i) (d : Fin (n+1) →₀ ℕ) :
    ((countFiber μ z l).markedPoly b).coeff d ≤
      (W:ℝ)^(3*S.card)*((countFiber μ z l').markedPoly b).coeff d := by
  have hp := (count_model hμ z l').marked_nonneg b d
  by_cases hd : ((countFiber μ z l).markedPoly b).coeff d=0
  · rw [hd]
    exact mul_nonneg (by positivity) hp
  obtain ⟨r,hr,hr'⟩ := marked_assignable _ _ hd
  have ha : Assignable d := ⟨r,hr,fun j ↦ openAdjacent_adjacent (hr' j)⟩
  have hw : 1≤(W:ℝ) := by exact_mod_cast Fin.pos (l 0)
  let c (i : Fin (n+1)) : ℝ := if i∈S then W else 1
  have hc (i) : 1≤c i := by unfold c; split;exact hw;exact le_rfl
  have hl (i) : ((W-(l' i).val:ℕ):ℝ)≤c i*((W-(l i).val:ℕ):ℝ) := by
    unfold c
    split
    · exact (show ((W-(l' i).val:ℕ):ℝ)≤W by exact_mod_cast Nat.sub_le _ _).trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.sub_pos_of_lt (l i).isLt))
    · next hi => rw [he _ hi,one_mul]
  have h := linearPencil_compare (markForm_pos (count_model hμ z l) b)
    (fun i ↦ markForm_compare hμ z b l l' i (hc i) (hl i)) d
  rw [mark_det,mark_det] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hp)
  rw [show (∏ i,c i^d i)=∏ i∈S,(W:ℝ)^d i by simp [c,ite_pow],prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ hw
  exact (sum_le_sum fun i (_ : i∈S) ↦ ha.le_three i).trans_eq (by simp [mul_comm])

end NHBandPoisson.RevisedOpen
