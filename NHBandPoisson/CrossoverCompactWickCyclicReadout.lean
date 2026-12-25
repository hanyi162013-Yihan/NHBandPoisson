module

public import NHBandPoisson.CrossoverCompactWickLocalCovariance
public import NHBandPoisson.CrossoverWickReadoutExpansion
public import NHBandPoisson.CrossoverCompactWickTruncation

/-! The cyclic score used in the compact bridge CLT is the sum of
the two-word local scores with the same filtered innovation rows. -/

@[expose] public noncomputable section

open Equiv
open scoped BigOperators Matrix

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin k

def crossoverCompactCyclicWickRows {L : ℕ} (w : ℕ→ℝ) (m : ℕ) (i : Fin L) (a : Fin 2) (j : Fin L) : ℝ :=
  ∑ d : Fin m,if (((finRotate L).symm^(d.val+(1-a.val))) i)=j then w d else 0

private theorem sum_functions_fin_three {I : Type*} [Fintype I] (f : (Fin 3→I)→ℝ) :
    (∑ x,f x)=∑ a : I,∑ b : I,∑ c : I,f ![a,b,c] := by
  let e : (Fin 3→I) ≃ I×(I×I) :=
    { toFun x := (x 0,x 1,x 2)
      invFun p := ![p.1,p.2.1,p.2.2]
      left_inv := fun x ↦ funext fun j ↦ by fin_cases j <;> rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ p : I×(I×I),f (e.symm p) := by
      apply Fintype.sum_equiv e
      intro x
      rw [e.symm_apply_apply]
    _ = _ := by
      simp_rw [Fintype.sum_prod_type]
      rfl

private theorem sum_three_fin_eq_range (m : ℕ) (F : ℕ→ℕ→ℕ→ℝ) :
    (∑ a : Fin m,∑ b : Fin m,∑ c : Fin m,F a.val b.val c.val)=
      ∑ a∈Finset.range m,∑ b∈Finset.range m,∑ c∈Finset.range m,F a b c := by
  have h₁ (a b : ℕ) := Fin.sum_univ_eq_sum_range (F a b) m
  simp_rw [h₁]
  have h₂ (a : ℕ) := Fin.sum_univ_eq_sum_range (fun b ↦ ∑ c∈Finset.range m,F a b c) m
  simp_rw [h₂]
  exact Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b∈Finset.range m,∑ c∈Finset.range m,F a b c) m

private theorem crossoverCompactColoredWord_eq_sum {L k : ℕ} (w : ℕ→ℝ) (m : ℕ)
    (i : Fin L) (a : Fin 3→Fin 2) (x : Fin L×I[k]→ℝ) :
    crossoverColoredWickTriple crossoverCompactCubicTraceTensor
      (crossoverCompactCyclicWickRows w m i ∘ a) x=
      ∑ c : Fin 3→I[k],∑ d : Fin 3→Fin m,
        (crossoverCompactCubicTraceTensor c*(∏ j,w (d j)))*
        crossoverChannelWickTriple (fun j ↦ (d j).val+(1-(a j).val)) c i x := by
  classical
  let p (j : Fin 3) (d : Fin m) : Fin L := (((finRotate L).symm^(d.val+(1-(a j).val))) i)
  have hRead (c : Fin 3→I[k]) :
      crossoverColoredWickReadout (crossoverCompactCyclicWickRows w m i ∘ a) c =
        fun j q ↦ ∑ d : Fin m,if (p j d,c j)=q then w d else 0 := by
    funext j q
    rcases q with ⟨time,color⟩
    by_cases h : color=c j
    · subst color
      simp [crossoverColoredWickReadout,crossoverCompactCyclicWickRows,p]
    · simp [crossoverColoredWickReadout,h,Ne.symm h]
  unfold crossoverColoredWickTriple
  simp_rw [hRead,crossoverFilteredWickTriple_eq_readoutSum,Finset.mul_sum,mul_assoc]
  rfl

set_option maxHeartbeats 7000000 in
theorem crossoverCompactWickScore_eq_sum_localScore {L k : ℕ} (w : ℕ→ℝ) (m : ℕ)
    (x : Fin L×I[k]→ℝ) :
    crossoverCompactWickScore (crossoverCompactHermitianBasis k) w m x=
      (Real.sqrt L)⁻¹*∑ i,crossoverCompactWickLocalScore k (crossoverCompactCyclicWickRows w m i) x := by
  classical
  unfold crossoverCompactWickScore crossoverNormalizedChannelWickSumOn
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let H := crossoverCompactHermitianBasis k
  let R := Finset.range m
  let g (s : Fin 2) : ℝ := (if s=0 then 1 else -1)/54
  let T (s : Fin 2) (a b c : I[k]) (d e f : ℕ) : ℝ :=
    (H a*H b*H c).trace.re*(w d*w e*w f)*
      crossoverChannelWickTriple ![d+1,e+s.val,f] ![a,b,c] i x
  let F (s : Fin 2) : ℝ := ∑ a,∑ b,∑ c,∑ d∈R,∑ e∈R,∑ f∈R,T s a b c d e f
  let U (s : Fin 2) := if s=0 then crossoverCompactCubicCurrentWord else crossoverCompactCubicPreviousWord
  have hLag (s : Fin 2) (d e f : Fin m) :
      (fun j : Fin 3 ↦ (![d,e,f] j).val+(1-(U s j).val))=![d.val+1,e.val+s.val,f.val] := by
    funext j
    fin_cases s <;> fin_cases j <;> rfl
  have hColor (s : Fin 2) :
      crossoverColoredWickTriple crossoverCompactCubicTraceTensor
        (crossoverCompactCyclicWickRows w m i ∘ U s) x=F s := by
    rw [crossoverCompactColoredWord_eq_sum,sum_functions_fin_three]
    unfold F
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sum_functions_fin_three]
    have hVal (d e f : Fin m) :
        (crossoverCompactCubicTraceTensor ![a,b,c]*(∏ j,w (![d,e,f] j)))*
          crossoverChannelWickTriple (fun j : Fin 3 ↦ (![d,e,f] j).val+(1-(U s j).val)) ![a,b,c] i x =
          T s a b c d.val e.val f.val := by
      rw [hLag,Fin.prod_univ_three]
      rfl
    simp_rw [hVal]
    exact sum_three_fin_eq_range m (T s a b c)
  have hTerm (s : Fin 2) (a b c : I[k]) (d e f : ℕ) :
      crossoverCompactWickCoefficient H w ((s,a,b,c),d,e,f)*
        crossoverChannelWickTriple (crossoverCompactWickLag ((s,a,b,c),d,e,f))
          (crossoverCompactWickLabel ((s,a,b,c),d,e,f)) i x=g s*T s a b c d e f := by
    simp only [crossoverCompactWickCoefficient,crossoverCompactWickMatrixCoefficient,
      crossoverCompactWickLag,crossoverCompactWickLabel,g,T]
    ring
  have hOld :
      (∑ b∈crossoverCompactWickTerms I[k] R,crossoverCompactWickCoefficient H w b*
        crossoverChannelWickTriple (crossoverCompactWickLag b) (crossoverCompactWickLabel b) i x)=
        ∑ s,g s*F s := by
    simp only [crossoverCompactWickTerms,Finset.sum_product,Fintype.sum_prod_type]
    unfold F
    simp only [Fintype.sum_prod_type]
    simp_rw [hTerm,Finset.mul_sum]
  rw [hOld,Fin.sum_univ_two,crossoverCompactWickLocalScore]
  have h₀ := hColor 0
  have h₁ := hColor 1
  simp only [U,ite_true,show (1:Fin 2)≠0 by decide,ite_false] at h₀ h₁
  rw [h₀,h₁]
  norm_num [g]
  ring

end NHBandPoisson
