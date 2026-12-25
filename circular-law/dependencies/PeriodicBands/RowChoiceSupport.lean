module

public import PeriodicBands.OriginalDeterminantSecondMoment

/-! # Row choices indexed by their exact support

An option-valued row choice is equivalent to a finite selected row set
together with its selected column function. The equivalence is exact,
including the empty support.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowChoiceSupport (a : ι → Option ι) : Finset ι :=
  Finset.univ.filter (fun i => (a i).isSome)

theorem mem_rowChoiceSupport (a : ι → Option ι) (i : ι) :
    i ∈ rowChoiceSupport a ↔ (a i).isSome = true := by
  simp [rowChoiceSupport]

def rowChoiceTarget (a : ι → Option ι) (i : rowChoiceSupport a) : ι :=
  (a i).get ((mem_rowChoiceSupport a i).mp i.property)

theorem rowChoiceTarget_spec (a : ι → Option ι) (i : rowChoiceSupport a) :
    some (rowChoiceTarget a i) = a i := Option.some_get _

def supportedRowChoice (I : Finset ι) (f : I → ι) (i : ι) : Option ι :=
  if hi : i ∈ I then some (f ⟨i, hi⟩) else none

@[simp] theorem supportedRowChoice_mem (I : Finset ι) (f : I → ι) (i : I) :
    supportedRowChoice I f i = some (f i) := by simp [supportedRowChoice, i.property]

@[simp] theorem supportedRowChoice_notMem (I : Finset ι) (f : I → ι) (i : ι) (hi : i ∉ I) :
    supportedRowChoice I f i = none := by simp [supportedRowChoice, hi]

@[simp] theorem rowChoiceSupport_supportedRowChoice (I : Finset ι) (f : I → ι) :
    rowChoiceSupport (supportedRowChoice I f) = I := by
  ext i
  by_cases hi : i ∈ I <;> simp [mem_rowChoiceSupport, supportedRowChoice, hi]

theorem supportedRowChoice_target (a : ι → Option ι) :
    supportedRowChoice (rowChoiceSupport a) (rowChoiceTarget a) = a := by
  funext i
  by_cases hi : i ∈ rowChoiceSupport a
  · simpa [supportedRowChoice, hi] using rowChoiceTarget_spec a ⟨i, hi⟩
  · have hNone : a i = none := by
      cases h : a i with
      | none => rfl
      | some j => exact False.elim (hi ((mem_rowChoiceSupport a i).mpr (by simp [h])))
    simp [supportedRowChoice, hi, hNone]

theorem supportedRowChoice_injective : Function.Injective
    (fun z : Σ I : Finset ι, (I → ι) => supportedRowChoice z.1 z.2) := by
  intro z z' h
  obtain ⟨I, f⟩ := z
  obtain ⟨J, g⟩ := z'
  have hI : I = J := by
    simpa only [rowChoiceSupport_supportedRowChoice] using congrArg rowChoiceSupport h
  subst J
  have hfg : f = g := by
    funext i
    have hi := congrFun h i
    simpa only [supportedRowChoice_mem, Option.some.injEq] using hi
  subst g
  rfl

def rowChoiceSupportEquiv : (Σ I : Finset ι, (I → ι)) ≃ (ι → Option ι) :=
  Equiv.ofBijective (fun z => supportedRowChoice z.1 z.2)
    ⟨supportedRowChoice_injective, fun a =>
      ⟨⟨rowChoiceSupport a, rowChoiceTarget a⟩, supportedRowChoice_target a⟩⟩

theorem row_choice_energy_sum_support (K D : Matrix ι ι ℂ) :
    determinantRowChoiceEnergy K D =
      ∑ I : Finset ι, ∑ f : I → ι, ‖rowChoiceDeterminant K D (supportedRowChoice I f)‖ ^ 2 := by
  unfold determinantRowChoiceEnergy
  rw [← Equiv.sum_comp rowChoiceSupportEquiv]
  exact Fintype.sum_sigma _

end PeriodicBands
