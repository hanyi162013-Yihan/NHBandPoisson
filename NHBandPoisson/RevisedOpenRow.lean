module

public import NHBandPoisson.RevisedOpenBond

/-! Normalized row second moments on the amplitude slots, including
the spectral slot and the individual centered block mark. -/

@[expose] public noncomputable section

open Matrix Finset
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def selected (A : Finset (Fin (n+1))) (j : Insertion n) :=
  match j with
  | none => A
  | some _ => ∅

def variance (j : Insertion n) (b : Fin (n+1)) : ℝ := if j=some b then 1 else 0

def physicalMoment (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (A : Finset (Fin (n+1))) (j : Insertion n) (r : Site W (n+1)) :=
  insertedMoment a z μ (traceColumn a μ (selected A j)) r +
    coordinateMoment (Fin.last n,a) ((openPathMassNeighborhood μ r.1 * variance j r.1:ℝ):ℂ)

theorem physicalMoment_spectral (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (A : Finset (Fin (n+1))) :
    physicalMoment a z μ A none=spectralMoment a z μ A := by
  funext r
  ext i j
  simp [physicalMoment,variance,selected,spectralMoment,coordinateMoment]

theorem physicalMoment_marked (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (A : Finset (Fin (n+1)))
    (b : Fin (n+1)) :
    physicalMoment a z μ A (some b)=markedMoment a z μ b := by
  have h : traceColumn a μ ∅=0 := by
    funext r
    simp [traceColumn,keepBlocks]
  funext r
  by_cases hr : r.1=b <;> simp [physicalMoment,variance,selected,h,markedMoment,hr,Ne.symm,eq_comm]

def slot (a : Fin W) (i : Fin (n+1)) : Site W (n+1) :=
  ((finRotate (n+1)).symm i,a)

theorem slot_zero (a : Fin W) : slot (n:=n) a 0=(Fin.last n,a) :=
  Prod.ext ((finRotate _).symm_apply_eq.mpr finRotate_last.symm) rfl

theorem slot_succ (a : Fin W) (e : Fin n) : slot a e.succ=(e.castSucc,a) :=
  Prod.ext ((finRotate _).symm_apply_eq.mpr (finRotate_of_lt e.isLt).symm) rfl

def bondBase (a : Fin W) (μ : Fin (n+1) → ℝ) (j : Insertion n) (b : Fin (n+1)) :=
  border (openCofactorBondMoment a μ b 0)
    ((openPathMassNeighborhood μ b * variance j b:ℝ):ℂ) 0 0

def bondSignal (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (A : Finset (Fin (n+1))) (j : Insertion n) (b : Fin (n+1)) : Fin (n+1) → ℂ :=
  Fin.cons (scaleRow W μ b * mask (selected A j) b) (bondMean a z μ b)

theorem traceColumn_apply (a : Fin W) (μ : Fin (n+1) → ℝ) (A : Finset (Fin (n+1)))
    (r : Site W (n+1)) :
    traceColumn a μ A r=if r.2=a then scaleRow W μ r.1 * mask A r.1 else 0 := by
  by_cases hr : r.2=a <;> by_cases hA : r.1∈A <;>
    simp [traceColumn,keepBlocks,alignedVector,scaleRow,mask,hr,hA]

theorem amplitude (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (A : Finset (Fin (n+1))) (j : Insertion n) (r : Site W (n+1)) (i l : Fin (n+1)) :
    let v := bondSignal a z μ A j r.1
    physicalMoment a z μ A j r (slot a i) (slot a l)=
      bondBase a μ j r.1 i l + if r.2=a then v i*conj (v l) else 0 := by
  dsimp only
  have he (e : Fin n) : (e.castSucc,a)≠(Fin.last n,a) :=
    fun h ↦ pathBond_castSucc_ne_last e (congrArg Prod.fst h)
  cases i using Fin.cases <;> cases l using Fin.cases <;>
    simp only [physicalMoment,Matrix.add_apply,insertedMoment,Matrix.of_apply,bondBase,border,
      bondSignal,slot_zero,slot_succ,ite_eq_right (he _),ite_true,
      Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,traceColumn_apply,coordinateMoment,
      baseMoment_bond hn a z hμ,baseMean_bond hn a z hμ] <;>
      by_cases h : r.2=a <;> simp [h,he,add_comm]

theorem mixed_zero (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (A : Finset (Fin (n+1))) (j : Insertion n) (r c : Site W (n+1))
    (hc : c.2≠a) (i : Fin (n+1)) :
    physicalMoment a z μ A j r (slot a i) c=0 ∧ physicalMoment a z μ A j r c (slot a i)=0 := by
  have hv : c≠(Fin.last n,a) := fun h ↦ hc (congrArg Prod.snd h)
  cases i using Fin.cases with
  | zero =>
    by_cases h : r.2=a
    · simp [physicalMoment,insertedMoment,slot_zero,hv,coordinateMoment,baseMean_transverse hn a z μ r c h hc]
    · simp [physicalMoment,insertedMoment,slot_zero,hv,coordinateMoment,traceColumn_apply,h]
  | succ e =>
    have he : (e.castSucc,a)≠(Fin.last n,a) := fun h ↦ pathBond_castSucc_ne_last e (congrArg Prod.fst h)
    obtain ⟨h₁,h₂⟩ := baseMoment_cross hn a z hμ r c hc e
    simp [physicalMoment,insertedMoment,slot_succ,hv,coordinateMoment,he,h₁,h₂]

theorem transverse (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (A : Finset (Fin (n+1))) (j : Insertion n) (r c d : Site W (n+1))
    (hc : c.2≠a) (hd : d.2≠a) :
    physicalMoment a z μ A j r c d =
      (if c=d ∧ OpenAdjacent r.1 c.1 then 1 else 0) +
        (if c=d ∧ r=c then ((3*W*‖z‖^2:ℝ):ℂ) else 0) := by
  have h₁ : c≠(Fin.last n,a) := fun h ↦ hc (congrArg Prod.snd h)
  have h₂ : d≠(Fin.last n,a) := fun h ↦ hd (congrArg Prod.snd h)
  simp [physicalMoment,insertedMoment,coordinateMoment,h₁,h₂,baseMoment_transverse hn a z hμ r c d hc hd]

end NHBandPoisson.RevisedOpen
