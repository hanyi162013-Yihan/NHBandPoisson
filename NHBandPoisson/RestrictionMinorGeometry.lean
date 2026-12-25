module

public import NHBandPoisson.ResolventRestrictionIdentity
public import NHBandPoisson.PinnedResolvent

/-! A site omitted inside a restriction leaves the same exterior sites
and the same cut bonds. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

def restrictionOmitEmbedding {I J : Type*} (e : J ↪ I) (a : J) :
    {x : J // x ≠ a} ↪ {x : I // x ≠ e a} :=
  ⟨fun x ↦ ⟨e x.val,fun h ↦ x.property (e.injective h)⟩,
    fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩

def restrictionOmitExteriorEquiv {I J : Type*} (e : J ↪ I) (a : J) :
    RestrictionExterior (restrictionOmitEmbedding e a) ≃ RestrictionExterior e where
  toFun v := ⟨v.val.val,fun h ↦ by
    obtain ⟨x,hx⟩ := h
    have hne : x ≠ a := fun hEq ↦ v.val.property (hx.symm.trans (congrArg e hEq))
    exact v.property ⟨⟨x,hne⟩,Subtype.ext hx⟩⟩
  invFun v := ⟨⟨v.val,fun h ↦ v.property ⟨a,h.symm⟩⟩,fun h ↦ by
    obtain ⟨x,hx⟩ := h
    exact v.property ⟨x.val,congrArg Subtype.val hx⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem principalMinor_submatrix_eq_restriction {W ℓ r : ℕ} (A : BandMatrix W ℓ)
    (e : Site W r ↪ Site W ℓ) (a : Site W r) :
    principalMinor (A.submatrix e e) a =
      (principalMinor A (e a)).submatrix (restrictionOmitEmbedding e a) (restrictionOmitEmbedding e a) := rfl

end NHBandPoisson
