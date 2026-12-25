module

public import NHBandPoisson.TheoremOneOne
public import Mathlib.Data.Nat.Find

/-! The fixed-tolerance versions of Theorem 1.1 give deterministic
vanishing errors with the stated polynomial exceptional probabilities. -/

@[expose] public section

open Filter
open scoped Topology ENNReal

namespace NHBandPoisson

/-- Turn eventual bounds at every fixed tolerance into one deterministic vanishing tolerance. -/
theorem exists_vanishing_error_eventually {p : ℕ → ℝ → Prop}
    (hp : ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,p n ε) :
    ∃ ε : ℕ → ℝ,(∀ n,0<ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,p n (ε n) := by
  classical
  let a (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
  have ha (k : ℕ) : 0<a k := by unfold a; positivity
  have hTail (k : ℕ) : ∃ N : ℕ,∀ n≥N,p n (a k) := eventually_atTop.mp (hp (a k) (ha k))
  choose N hN using hTail
  let k (n : ℕ) := Nat.findGreatest (fun j ↦ N j≤n) n
  have hk : Tendsto k atTop atTop := tendsto_atTop.2 (fun j ↦ by
    filter_upwards [eventually_ge_atTop (max j (N j))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn))
  refine ⟨fun n ↦ a (k n),fun n ↦ ha (k n),?_,?_⟩
  · have hA : Tendsto (fun j : ℕ ↦ (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp hA).comp hk
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (k n) n (Nat.findGreatest_spec (P:=fun j ↦ N j≤n) (Nat.zero_le n) hn)

/-- One spare power of the matrix size absorbs the constant in a polynomial tail bound. -/
theorem polynomialTail_succ_eventually_one (W L : ℕ → ℕ) (D : ℝ)
    {E : (n : ℕ) → Set (BandMatrix (W n) (L n))}
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : HasPolynomialTail W L (D+1) E) :
    ∀ᶠ n in atTop,matrixLaw (W n) (L n) (E n)≤
      ENNReal.ofReal (((W n*L n:ℕ):ℝ)^(-D)) := by
  obtain ⟨C,hC,hE⟩ := h
  have hN' : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hE,(tendsto_atTop.1 hN') C] with n hn hCn
  let N := ((W n*L n:ℕ):ℝ)
  have hPos : 0<N := hC.trans_le hCn
  refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
  change C*N^(-(D+1))≤N^(-D)
  rw [show -(D+1)=-D-1 by ring,Real.rpow_sub hPos,Real.rpow_one]
  rw [← mul_div_assoc,div_le_iff₀ hPos]
  rw [mul_comm (N^(-D)) N]
  exact mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hPos.le _)

/-- Theorem 1.1 with a deterministic (o(1)) in the exponent and in
the relative block-mass error. Each exceptional probability is eventually
at most (N^{-D}). -/
theorem theorem1_1_vanishingError
    (W L : ℕ → ℕ) (δ D : ℝ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hδ : 0<δ) (hδ' : δ<1) (hD : 0<D) :
    (Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop atTop →
      ∃ ε : ℕ → ℝ,(∀ n,0<ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,matrixLaw (W n) (L n)
          (bad δ norm (((W n*L n:ℕ):ℝ)^(-(1/2:ℝ)+ε n)))≤
          ENNReal.ofReal (((W n*L n:ℕ):ℝ)^(-D))) ∧
    (Tendsto (fun n ↦ (W n:ℝ)^2/
      (((W n*L n:ℕ):ℝ)*Real.log ((W n*L n:ℕ):ℝ))) atTop atTop →
      ∃ ε : ℕ → ℝ,(∀ n,0<ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,matrixLaw (W n) (L n)
          (bad δ (fun v ↦ max
            (‖v‖-(((W n*L n:ℕ):ℝ)^(-(1/2:ℝ)+ε n)))
            (relativeBlockError v-ε n)) 0)≤
          ENNReal.ofReal (((W n*L n:ℕ):ℝ)^(-D))) := by
  obtain ⟨hSup,hMass⟩ := theorem1_1 W L δ (D+1) hW hL hN hδ hδ' (by positivity)
  constructor
  · intro hWide
    refine exists_vanishing_error_eventually (p:=fun n ε ↦
      matrixLaw (W n) (L n) (bad δ norm (((W n*L n:ℕ):ℝ)^(-(1/2:ℝ)+ε)))≤
        ENNReal.ofReal (((W n*L n:ℕ):ℝ)^(-D))) ?_
    intro ε hε
    exact polynomialTail_succ_eventually_one W L D hN (hSup hWide ε hε)
  · intro hWide
    refine exists_vanishing_error_eventually (p:=fun n ε ↦
      matrixLaw (W n) (L n) (bad δ (fun v ↦ max
        (‖v‖-(((W n*L n:ℕ):ℝ)^(-(1/2:ℝ)+ε))) (relativeBlockError v-ε)) 0)≤
        ENNReal.ofReal (((W n*L n:ℕ):ℝ)^(-D))) ?_
    intro ε hε
    exact polynomialTail_succ_eventually_one W L D hN (hMass hWide ε hε)

end NHBandPoisson
