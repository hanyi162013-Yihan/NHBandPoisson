module

public import NHBandPoisson.JointConstraintChartRaw
public import NHBandPoisson.OpenResolventEntryWitness

/-! The fixed diagonal and successor pivots lie in the support of an
ordinary open Gaussian block band. -/

@[expose] public section

namespace NHBandPoisson

def openJointScalarSiteEquiv (W ℓ : ℕ) (hW : 0<W) (hℓ : 0<ℓ) :
    Fin ((ℓ*W-1)+1) ≃ Site W ℓ :=
  (finCongr (Nat.sub_add_cancel (show 1≤ℓ*W from Nat.mul_pos hℓ hW))).trans finProdFinEquiv.symm

theorem openAdjacent_openJointScalarSiteEquiv_succ (W ℓ : ℕ) (hW : 0<W) (hℓ : 0<ℓ)
    (i : Fin (ℓ*W-1)) :
    OpenAdjacent ((openJointScalarSiteEquiv W ℓ hW hℓ) i.castSucc).1
      ((openJointScalarSiteEquiv W ℓ hW hℓ) i.succ).1 := by
  apply openAdjacent_of_scalar_successor hW
  rw [openJointScalarSiteEquiv,Equiv.trans_apply,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

def jointOpenPivotEntry (W ℓ : ℕ) (hW : 0<W) (hℓ : 0<ℓ) :
    Fin ((ℓ*W-1)+1) ⊕ Fin (ℓ*W-1) → OpenDirectedEntry W ℓ :=
  Sum.elim
    (fun i ↦ ⟨((openJointScalarSiteEquiv W ℓ hW hℓ) i,(openJointScalarSiteEquiv W ℓ hW hℓ) i),Or.inl rfl⟩)
    (fun e ↦ ⟨((openJointScalarSiteEquiv W ℓ hW hℓ) e.castSucc,
      (openJointScalarSiteEquiv W ℓ hW hℓ) e.succ),openAdjacent_openJointScalarSiteEquiv_succ W ℓ hW hℓ e⟩)

theorem jointOpenPivotEntry_injective (W ℓ : ℕ) (hW : 0<W) (hℓ : 0<ℓ) :
    Function.Injective (jointOpenPivotEntry W ℓ hW hℓ) := by
  let E := openJointScalarSiteEquiv W ℓ hW hℓ
  intro p q h
  have hF := congrArg (fun a : OpenDirectedEntry W ℓ ↦ a.val.1) h
  have hS := congrArg (fun a : OpenDirectedEntry W ℓ ↦ a.val.2) h
  rcases p with p | p <;> rcases q with q | q
  · exact congrArg Sum.inl (E.injective hF)
  · exfalso
    have h₁ : p=q.castSucc := E.injective hF
    have h₂ : p=q.succ := E.injective hS
    have h₃ := congrArg Fin.val (h₁.symm.trans h₂)
    simp only [Fin.val_succ,Fin.val_castSucc] at h₃
    omega
  · exfalso
    have h₁ : p.castSucc=q := E.injective hF
    have h₂ : p.succ=q := E.injective hS
    have h₃ := congrArg Fin.val (h₁.trans h₂.symm)
    simp only [Fin.val_succ,Fin.val_castSucc] at h₃
    omega
  · exact congrArg Sum.inr (Fin.castSucc_injective _ (E.injective hF))

end NHBandPoisson
