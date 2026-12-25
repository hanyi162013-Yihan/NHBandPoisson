module

public import NHBandPoisson.CrossoverCompactWickInnovations
public import NHBandPoisson.CrossoverCompactGaussianFilter

/-! The phase of the compact Gaussian action is a normalized
finite-channel Wick sum with at most one extra lag. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

abbrev CrossoverCompactWickTerm (I : Type*) :=
  (Fin 2 × (I × (I × I))) × (ℕ × (ℕ × ℕ))

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactWickTerms (I : Type*) [Fintype I] [DecidableEq I] (T : Finset ℕ) :
    Finset (CrossoverCompactWickTerm I) :=
  Finset.univ ×ˢ (T ×ˢ (T ×ˢ T))

def crossoverCompactWickLag (b : CrossoverCompactWickTerm I) : Fin 3→ℕ :=
  ![b.2.1+1,b.2.2.1+b.1.1.val,b.2.2.2]

def crossoverCompactWickLabel (b : CrossoverCompactWickTerm I) : Fin 3→I :=
  ![b.1.2.1,b.1.2.2.1,b.1.2.2.2]

def crossoverCompactWickMatrixCoefficient (H : I→M) (b : Fin 2 × (I × (I × I))) : ℝ :=
  (if b.1=0 then 1 else -1)*(H b.2.1*H b.2.2.1*H b.2.2.2).trace.re/54

def crossoverCompactWickCoefficient (H : I→M) (w : ℕ→ℝ)
    (b : CrossoverCompactWickTerm I) : ℝ :=
  crossoverCompactWickMatrixCoefficient H b.1*(w b.2.1*w b.2.2.1*w b.2.2.2)

theorem crossoverCompactWickLag_le {m : ℕ} {b : CrossoverCompactWickTerm I}
    (hb : b∈crossoverCompactWickTerms I (Finset.range m)) (i : Fin 3) :
    crossoverCompactWickLag b i≤m := by
  simp only [crossoverCompactWickTerms,Finset.mem_product,Finset.mem_univ,true_and,Finset.mem_range] at hb
  have h := b.1.1.isLt
  fin_cases i
  · change b.2.1+1≤m
    omega
  · change b.2.2.1+b.1.1.val≤m
    omega
  · change b.2.2.2≤m
    omega

theorem sum_abs_crossoverCompactWickCoefficient (H : I→M) (T : Finset ℕ) (w : ℕ→ℝ) :
    (∑ b∈crossoverCompactWickTerms I T,|crossoverCompactWickCoefficient H w b|)=
      (∑ b : Fin 2 × (I × (I × I)), |crossoverCompactWickMatrixCoefficient H b|)*
        (∑ d∈T,|w d|)^3 := by
  unfold crossoverCompactWickTerms crossoverCompactWickCoefficient
  simp only [Finset.sum_product,abs_mul]
  simp_rw [mul_assoc,← Finset.mul_sum,← Finset.sum_mul]
  ring

private theorem exists_finRotate_symm_pow_apply_eq {L : ℕ} [NeZero L] (i j : Fin L) :
    ∃ a : ℕ, ((finRotate L).symm ^ a) i=j := by
  refine ⟨(i-j).val,?_⟩
  rw [finRotate_symm_pow_apply_sub_cast,show Fin.ofNat L (i-j).val=i-j from
    Fin.ext (Nat.mod_eq_of_lt (i-j).isLt),sub_sub_cancel]

set_option maxHeartbeats 6000000 in
theorem crossoverNormalizedChannelWickSumOn_compact {L : ℕ} [NeZero L]
    (H : I→M) (q : ℝ) (T : Finset ℕ) (w : ℕ→ℝ) (x : Fin L×I→ℝ) :
    let p := (finRotate L).symm
    let X := crossoverCompactFilteredMatrix H p T w x
    crossoverNormalizedChannelWickSumOn (crossoverCompactWickTerms I T) crossoverCompactWickLag
      crossoverCompactWickLabel (crossoverCompactWickCoefficient H w) Finset.univ x =
      (Real.sqrt L)⁻¹*∑ i,(ginibreAngularLogCubic q (X (p i)) (X i)).im := by
  intro p X
  rw [sum_ginibreAngularLogCubic_im_eq_compactWickInnovations H p
    exists_finRotate_symm_pow_apply_eq T w x q]
  dsimp only
  unfold crossoverNormalizedChannelWickSumOn
  rw [Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold crossoverCompactWickTerms
  rw [Finset.sum_product,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hu₀ : (fun j : Fin 3 ↦
      ((p^(crossoverCompactWickLag (((0,(a,b,c)),d):CrossoverCompactWickTerm I) j)) i,
        crossoverCompactWickLabel (((0,(a,b,c)),d):CrossoverCompactWickTerm I) j)) =
      ![((p^d.1) (p i),a),((p^d.2.1) i,b),((p^d.2.2) i,c)] := by
    funext j
    fin_cases j <;> simp [crossoverCompactWickLag,crossoverCompactWickLabel,pow_succ,Equiv.Perm.mul_apply]
  have hu₁ : (fun j : Fin 3 ↦
      ((p^(crossoverCompactWickLag (((1,(a,b,c)),d):CrossoverCompactWickTerm I) j)) i,
        crossoverCompactWickLabel (((1,(a,b,c)),d):CrossoverCompactWickTerm I) j)) =
      ![((p^d.1) (p i),a),((p^d.2.1) (p i),b),((p^d.2.2) i,c)] := by
    funext j
    fin_cases j <;> simp [crossoverCompactWickLag,crossoverCompactWickLabel,pow_succ,Equiv.Perm.mul_apply]
  change crossoverCompactWickMatrixCoefficient H (0,(a,b,c))*(w d.1*w d.2.1*w d.2.2)*
      crossoverWickTriple _ x+
    crossoverCompactWickMatrixCoefficient H (1,(a,b,c))*(w d.1*w d.2.1*w d.2.2)*
      crossoverWickTriple _ x=_
  rw [hu₀,hu₁]
  simp only [crossoverCompactWickMatrixCoefficient,
    show (1:Fin 2)≠0 by decide,ite_true,ite_false,one_mul,neg_one_mul]
  ring

end NHBandPoisson
