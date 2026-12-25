module

public import NHBandPoisson.ColumnDensityScales

/-! Local comparison with the table obtained by rounding a set of
rows while leaving the exterior fixed. The optional predicate allows
a preliminary restriction on the global flux in the cyclic case. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {I Ω : Type*} [Fintype I] [DecidableEq I]
    {P : I → I → Prop} [DecidableRel P] {S : Finset I} {p : I × I}

def edgeBoundary (P : I → I → Prop) [DecidableRel P] (S : Finset I) :=
  (S ×ˢ (univ \ S)).filter fun p ↦ P p.1 p.2

theorem mem_edgeBoundary : p∈edgeBoundary P S ↔ p.1∈S ∧ p.2∉S ∧ P p.1 p.2 := by
  simp [edgeBoundary,and_assoc]

def boundaryCost (P : I → I → Prop) [DecidableRel P] (W : ℕ) (physical S : Finset I) (e : I → ℝ) :=
  (∑ p∈edgeBoundary P S,e p.2) + ((S ∩ physical).card:ℝ)*W

def Admissible (P : I → I → Prop) [DecidableRel P] (W : ℕ) (ε : ℝ) (S : Finset I) (e : I → ℝ) :=
  ∀ p∈edgeBoundary P S,e p.2≤ε*W

abbrev RowCode (W : ℕ) := Fin 4 → Fin (W+1)

def LocalComparison (P : I → I → Prop) [DecidableRel P] (W : ℕ) (physical : Finset I)
    (C ε : ℝ) (U : Finset Ω) (p : Ω → ℝ) (e : Ω → I → ℝ) (code : Ω → I → RowCode W)
    (allowed : Ω → Prop) (S : Finset I) : Prop :=
  ∀ x∈U,0<p x → allowed x → Admissible P W ε S (e x) → ∃ y∈U,
    (∀ i∉S,code x i=code y i) ∧ p x ≤
      Real.exp (C*((S.card:ℝ)*Real.log (2*(W:ℝ))+boundaryCost P W physical S (e x))-
        (∑ i∈S,e x i)/32) * p y

def costFactor (C : ℝ) := 32*(C+20)

end NHBandPoisson.RevisedOpen
