module

public import NHBandPoisson.CrossoverAdjacentWickVariance
public import NHBandPoisson.CrossoverFrameWickGaussianApproximation

/-! The Wick score of the positive frame action is an adjacent cubic
in the cyclic Gaussian readouts. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "B[" k "]" => CrossoverCubicWickComponent k

def crossoverFrameWickComponentLag {k : ℕ} (b : B[k]) (i : Fin 3) : Fin 2 :=
  (crossoverFrameCubicComplexIndex b.1 i).1

def crossoverFrameWickComponentLabel {k : ℕ} (b : B[k]) (i : Fin 3) : K[k] :=
  crossoverOrientedComponentRealLabel (crossoverFrameCubicComplexIndex b.1 i).2
    ((![b.2.1,b.2.2.1,b.2.2.2] : Fin 3→Fin 2) i)

private theorem sum_fin_three_functions_eq_range (m : ℕ) (f : ℕ→ℕ→ℕ→ℝ) :
    (∑ d : Fin 3→Fin m,f (d 0).val (d 1).val (d 2).val)=
      ∑ p∈Finset.range m,∑ q∈Finset.range m,∑ r∈Finset.range m,f p q r := by
  let e : (Fin 3→Fin m) ≃ Fin m×(Fin m×Fin m) :=
    { toFun := fun d ↦ (d 0,d 1,d 2)
      invFun := fun p ↦ ![p.1,p.2.1,p.2.2]
      left_inv := fun d ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm (fun d ↦ f (d 0).val (d 1).val (d 2).val)]
  simp only [Fintype.sum_prod_type]
  change (∑ p : Fin m,∑ q : Fin m,∑ r : Fin m,f p.val q.val r.val)=_
  have h₁ (p q : ℕ) := Fin.sum_univ_eq_sum_range (f p q) m
  simp_rw [h₁]
  have h₂ (p : ℕ) := Fin.sum_univ_eq_sum_range (fun q ↦ ∑ r∈Finset.range m,f p q r) m
  simp_rw [h₂]
  exact Fin.sum_univ_eq_sum_range (fun p ↦ ∑ q∈Finset.range m,∑ r∈Finset.range m,f p q r) m

set_option maxHeartbeats 7000000 in
theorem crossoverNormalizedFrameWickSum_eq_adjacentWickScore {k L : ℕ} (q : ℝ) (w : ℕ→ℝ)
    (m : ℕ) (x : Fin L×K[k]→ℝ) :
    crossoverNormalizedFrameWickSum q w m x=
      crossoverAdjacentWickScore (crossoverCubicWickComponentCoefficient q)
        crossoverFrameWickComponentLag crossoverFrameWickComponentLabel w m x := by
  classical
  let a := crossoverFrameWickComponentLag (k:=k)
  let u := crossoverFrameWickComponentLabel (k:=k)
  let c := crossoverCubicWickComponentCoefficient (k:=k) q
  change (Real.sqrt L)⁻¹*crossoverFrameInnovationWickSumOn q (Finset.range m) w Finset.univ x=
    crossoverAdjacentWickScore c a u w m x
  rw [← crossoverNormalizedChannelWickSumOn_frame]
  unfold crossoverNormalizedChannelWickSumOn crossoverAdjacentWickScore
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold crossoverAdjacentWickLocal
  simp only [crossoverCubicWickTerms,Finset.univ_product_univ,Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let F (p q r : ℕ) :=
    w p*w q*w r*crossoverChannelWickTriple (crossoverCubicWickLag (b,p,q,r))
      (crossoverCubicWickLabel (b,p,q,r)) i x
  have hTerm (p₀ p₁ p₂ : ℕ) :
      crossoverCubicWickCoefficient q w (b,p₀,p₁,p₂)*
        crossoverChannelWickTriple (crossoverCubicWickLag (b,p₀,p₁,p₂))
          (crossoverCubicWickLabel (b,p₀,p₁,p₂)) i x=c b*F p₀ p₁ p₂ := by
    unfold F c crossoverCubicWickCoefficient
    ring
  have hLag (d : Fin 3→Fin m) (j : Fin 3) :
      (d j).val+(a b j).val=crossoverCubicWickLag (b,(d 0).val,(d 1).val,(d 2).val) j := by
    fin_cases j <;> rfl
  have hRow : (fun j ↦ crossoverAdjacentWickRow w m i (a b j) (u b j))=
      fun j p ↦ ∑ d : Fin m,
        if (((finRotate L).symm^(d.val+(a b j).val)) i,u b j)=p then w d else 0 := by
    funext j p
    exact crossoverAdjacentWickRow_eq_sum w m i (a b j) (u b j) p
  simp_rw [hTerm,← Finset.mul_sum]
  rw [hRow,crossoverFilteredWickTriple_eq_readoutSum]
  congr 1
  have hEval (d : Fin 3→Fin m) : (∏ j,w (d j))*crossoverWickTriple
        (fun j ↦ (((finRotate L).symm^((d j).val+(a b j).val)) i,u b j)) x=
      F (d 0).val (d 1).val (d 2).val := by
    simp only [hLag,F,Fin.prod_univ_three,crossoverChannelWickTriple]
    rfl
  simp_rw [hEval,sum_fin_three_functions_eq_range]

end NHBandPoisson
