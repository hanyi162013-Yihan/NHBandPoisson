module

public import NHBandPoisson.CrossoverRankOneLocalDeterminant
public import NHBandPoisson.CrossoverRankOneRadialSubstitution

/-! The radials at the regular angular sites of the bordered
rank-one operator can be integrated exactly while the defect
radials remain fixed. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
local notation "J" => Fin (l+1)
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "K" => (I ⊕ I)

def crossoverRankOneLocalBorder (b y : J → ℝ) (R : J → ℂ) (a : ℂ)
    (P : Matrix K N ℂ) (Q : Matrix N K ℂ) : Matrix (K ⊕ N) (K ⊕ N) ℂ :=
  Matrix.fromBlocks (crossoverRankOneLocalGauged b y R a) P Q 0

def crossoverRankOneReplaceRadials (S : Finset J) (z : S → ℂ) (R : J → ℂ) (i : J) : ℂ :=
  if h : i ∈ S then z ⟨i,h⟩ else R i

def crossoverRankOneBorderRadialColumn (i : J) : (K ⊕ N) → ℂ :=
  Pi.single (.inl (.inl (i,0,0))) 1

private theorem sum_crossoverRankOneReplaceRadials {S : Finset J} (z : S → ℂ) (i j : J) :
    (∑ k : S, if i=k.val ∧ j=k.val then z k else 0) =
      if i=j then crossoverRankOneReplaceRadials S z 0 i else 0 := by
  by_cases hij : i=j
  · subst j
    simp only [and_self,ite_true]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single ⟨i,hi⟩,crossoverRankOneReplaceRadials,dite_eq_left hi]
      · simp
      · intro k _ hk
        have hki : i ≠ k.val := fun h ↦ hk (Subtype.ext h.symm)
        exact ite_eq_right hki
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [crossoverRankOneReplaceRadials,dite_eq_right hi,Pi.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun (h : i=k.val) ↦ hi ?_)
      rw [h]
      exact k.property
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun h ↦ hij (h.1.trans h.2.symm))

theorem crossoverRankOneLocalBorder_replaceRadials (b y : J → ℝ) (a : ℂ)
    (P : Matrix K N ℂ) (Q : Matrix N K ℂ) (S : Finset J) (R : J → ℂ) (z : S → ℂ) :
    crossoverRankOneLocalBorder b y (crossoverRankOneReplaceRadials S z R) a P Q =
      crossoverRankOneLocalBorder b y (crossoverRankOneReplaceRadials S 0 R) a P Q +
        ∑ i : S, z i • vecMulVec (crossoverRankOneBorderRadialColumn i.val)
          (crossoverRankOneBorderRadialColumn i.val) := by
  ext (i|i) (j|j)
  all_goals simp only [crossoverRankOneLocalBorder,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,crossoverRankOneBorderRadialColumn,Pi.single_apply]
  · rcases i with ⟨i,c,d⟩|i <;> rcases j with ⟨j,f,e⟩|j
    · have hc : c=0 := Subsingleton.elim _ _
      have hd : d=0 := Subsingleton.elim _ _
      have hf : f=0 := Subsingleton.elim _ _
      have he : e=0 := Subsingleton.elim _ _
      subst c; subst d; subst f; subst e
      simp only [crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,crossoverRankOneScalarMatrix,
        and_true,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,Sum.inl.injEq,Prod.mk.injEq,
        ite_mul,mul_ite,one_mul,zero_mul,mul_zero,← ite_and]
      rw [sum_crossoverRankOneReplaceRadials z j i]
      by_cases hij : i=j
      · subst j
        simp only [ite_true,crossoverRankOneReplaceRadials]
        split_ifs <;> simp
      · simp only [hij,Ne.symm hij,ite_false,add_zero]
    all_goals
      simp [crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented]
  all_goals simp [Finset.sum_const_zero]

theorem integral_crossoverRankOneLocalBorder_regularRadialsOn_eq_mean
    (b y : J → ℝ) (a : ℂ) (P : Matrix K N ℂ) (Q : Matrix N K ℂ)
    (S : Finset J) (R : J → ℂ) (n : ℕ) (W : ℝ) (q : ℂ) (T : J → ℂ)
    (hS : ∀ i ∈ S, crossoverRankOneRadialMoment n 0 W q (T i) ≠ 0) :
    (∫ x : S → ℝ, (∏ i : S, (q+T i.val*(x i/W:ℝ))^n) *
        (crossoverRankOneLocalBorder b y
          (crossoverRankOneReplaceRadials S (fun i ↦ ((x i/W:ℝ):ℂ)) R) a P Q).det
          ∂Measure.pi (fun _ ↦ expMeasure 1)) =
      (∏ i : S, crossoverRankOneRadialMoment n 0 W q (T i.val)) *
        (crossoverRankOneLocalBorder b y (crossoverRankOneReplaceRadials S
          (fun i ↦ crossoverRankOneRadialMoment n 1 W q (T i.val) /
            crossoverRankOneRadialMoment n 0 W q (T i.val)) R) a P Q).det := by
  have hE (x : S → ℝ) := crossoverRankOneLocalBorder_replaceRadials b y a P Q S R
    (fun i ↦ ((x i/W:ℝ):ℂ))
  simp_rw [hE]
  rw [crossoverRankOneLocalBorder_replaceRadials b y a P Q S R
    (fun i ↦ crossoverRankOneRadialMoment n 1 W q (T i.val) /
      crossoverRankOneRadialMoment n 0 W q (T i.val))]
  exact integral_crossoverRankOneRadials_eq_mean _ _ _ n W q (fun i : S ↦ T i.val)
    (fun i ↦ hS i.val i.property)

end NHBandPoisson
