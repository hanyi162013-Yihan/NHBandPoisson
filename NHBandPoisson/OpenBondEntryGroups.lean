module

public import NHBandPoisson.OpenBondProfile
public import NHBandPoisson.IndependentEntryObservables

/-! The two directed bonds between neighboring blocks form disjoint
Gaussian entry families for distinct edges. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

abbrev OpenBondEntry (W : ℕ) := Bool × (Fin W × Fin W)

def openBondLeftBlock (e : Fin n) (backward : Bool) : Fin (n+1) :=
  if backward then e.succ else e.castSucc

def openBondRightBlock (e : Fin n) (backward : Bool) : Fin (n+1) :=
  if backward then e.castSucc else e.succ

theorem openAdjacent_openBond (e : Fin n) (backward : Bool) :
    OpenAdjacent (openBondLeftBlock e backward) (openBondRightBlock e backward) := by
  cases backward
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem openBondLeftBlock_injective (e : Fin n) : Function.Injective (openBondLeftBlock e) := by
  intro b c he
  cases b <;> cases c <;> try rfl
  all_goals
    have hv := congrArg Fin.val he
    simp [openBondLeftBlock] at hv

def openBondEntryEmbedding (W : ℕ) (e : Fin n) : OpenBondEntry W ↪ OpenDirectedEntry W (n+1) where
  toFun t := ⟨((openBondLeftBlock e t.1,t.2.1),(openBondRightBlock e t.1,t.2.2)),openAdjacent_openBond e t.1⟩
  inj' := by
    intro u v h
    have hB := congrArg (fun t : OpenDirectedEntry W (n+1) ↦ t.val.1.1) h
    have hI := congrArg (fun t : OpenDirectedEntry W (n+1) ↦ t.val.1.2) h
    have hJ := congrArg (fun t : OpenDirectedEntry W (n+1) ↦ t.val.2.2) h
    exact Prod.ext (openBondLeftBlock_injective e hB) (Prod.ext hI hJ)

theorem openBond_blocks_identify_edge (e f : Fin n) (b c : Bool)
    (h₁ : openBondLeftBlock e b=openBondLeftBlock f c)
    (h₂ : openBondRightBlock e b=openBondRightBlock f c) : e=f := by
  have hL := congrArg Fin.val h₁
  have hR := congrArg Fin.val h₂
  apply Fin.ext
  cases b <;> cases c <;>
    simp only [openBondLeftBlock,openBondRightBlock,Bool.false_eq_true,ite_false,ite_true,
      Fin.val_castSucc,Fin.val_succ] at hL hR <;> omega

theorem disjoint_openBondEntryEmbedding (W : ℕ) (e f : Fin n) (h : e≠f) :
    Disjoint (Set.range (openBondEntryEmbedding W e)) (Set.range (openBondEntryEmbedding W f)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  apply h.symm
  apply openBond_blocks_identify_edge f e v.1 u.1
  · exact congrArg (fun t : OpenDirectedEntry W (n+1) ↦ t.val.1.1) hv
  · exact congrArg (fun t : OpenDirectedEntry W (n+1) ↦ t.val.2.1) hv

def assembleOpenBond {W : ℕ} (x : OpenBondEntry W → ℂ) (backward : Bool) :
    Matrix (Fin W) (Fin W) ℂ := fun i j ↦ x (backward,i,j)

noncomputable def openBondSquareFromEntries (x : OpenBondEntry W → ℂ) : ℝ :=
  max (matrixSquareMass (assembleOpenBond x false)) (matrixSquareMass (assembleOpenBond x true))

theorem measurable_openBondSquareFromEntries (W : ℕ) : Measurable (openBondSquareFromEntries (W := W)) := by
  have h (b : Bool) : Measurable (fun x : OpenBondEntry W → ℂ ↦ assembleOpenBond x b) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_pi_apply (b,i,j)
  exact (measurable_matrixSquareMass.comp (h false)).max (measurable_matrixSquareMass.comp (h true))

theorem openBondSquareProfile_assemble (x : OpenDirectedEntry W (n+1) → ℂ) (e : Fin n) :
    openBondSquareProfile (assembleOpen x) e=openBondSquareFromEntries (fun j ↦ x (openBondEntryEmbedding W e j)) := by
  have h (b : Bool) : extractBlock (assembleOpen x) (openBondLeftBlock e b) (openBondRightBlock e b) =
      assembleOpenBond (fun j ↦ x (openBondEntryEmbedding W e j)) b := by
    ext i j
    simp only [extractBlock,Matrix.of_apply,assembleOpen,dite_eq_left (openAdjacent_openBond e b)]
    rfl
  unfold openBondSquareProfile openBondSquareFromEntries
  rw [← h false,← h true]
  rfl

/-- Bond sizes on distinct edges come from independent copies of the
same pair of directed Gaussian blocks. -/
theorem measurePreserving_openBondSquareProfile (W n : ℕ) :
    MeasurePreserving (openBondSquareProfile (W := W) (n := n)) (openMatrixLaw W (n+1))
      (Measure.pi (fun _ : Fin n ↦
        (Measure.pi (fun _ : OpenBondEntry W ↦ entryLaw W)).map openBondSquareFromEntries)) := by
  let E := openBondEntryEmbedding (n := n) W
  let ν := (Measure.pi (fun _ : OpenBondEntry W ↦ entryLaw W)).map openBondSquareFromEntries
  have hE := measurePreserving_pi_disjoint_groups E (disjoint_openBondEntryEmbedding W) (entryLaw W)
  have hV : MeasurePreserving openBondSquareFromEntries
      (Measure.pi (fun _ : OpenBondEntry W ↦ entryLaw W)) ν := ⟨measurable_openBondSquareFromEntries W,rfl⟩
  have h := (measurePreserving_pi _ _ (fun _ : Fin n ↦ hV)).comp hE
  have hEq : (openBondSquareProfile (W := W) (n := n)) ∘ assembleOpen =
      (fun x : OpenDirectedEntry W (n+1) → ℂ ↦
        fun e : Fin n ↦ openBondSquareFromEntries (fun j ↦ x (E e j))) :=
    funext fun x ↦ funext (openBondSquareProfile_assemble x)
  refine ⟨measurable_openBondSquareProfile W n,?_⟩
  unfold openMatrixLaw
  rw [Measure.map_map (measurable_openBondSquareProfile W n) (continuous_assembleOpen W (n+1)).measurable,hEq]
  exact h.map_eq

end NHBandPoisson
