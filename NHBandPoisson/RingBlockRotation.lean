module

public import NHBandPoisson.BoxBondExteriorMoment
public import NHBandPoisson.CyclicBlockGeometry

/-! Rotation of the block labels preserves the periodic Gaussian law. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W ℓ : ℕ}

def supportedBoxEntryReindex (P : BoxEntrySupport W ℓ) (e : Site W ℓ ≃ Site W ℓ)
    (h : ∀ i j, P (e i,e j) ↔ P (i,j)) : SupportedBoxEntry P ≃ SupportedBoxEntry P where
  toFun x := ⟨(e x.val.1,e x.val.2),(h _ _).mpr x.property⟩
  invFun x := ⟨(e.symm x.val.1,e.symm x.val.2),(h _ _).mp (by simpa using x.property)⟩
  left_inv x := Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv x := Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

theorem supportedBoxLaw_map_reindex (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (e : Site W ℓ ≃ Site W ℓ) (h : ∀ i j, P (e i,e j) ↔ P (i,j)) :
    (supportedBoxLaw P).map (fun A ↦ A.submatrix e e)=supportedBoxLaw P := by
  let E := (supportedBoxEntryReindex P e h).toEmbedding
  let F (x : SupportedBoxEntry P → ℂ) := fun j ↦ x (E j)
  let T (A : BandMatrix W ℓ) := A.submatrix e e
  have hF := measurePreserving_pi_restrict_embedding E (entryLaw W)
  have hT : Measurable T := (continuous_id.matrix_submatrix e e).measurable
  have he : T ∘ assembleSupportedBox P=assembleSupportedBox P ∘ F := by
    funext x i j
    change assembleSupportedBox P x (e i) (e j)=assembleSupportedBox P (F x) i j
    by_cases hp : P (i,j)
    · rw [assembleSupportedBox,assembleSupportedBox,dite_eq_left hp,dite_eq_left ((h i j).mpr hp)]
      rfl
    · rw [assembleSupportedBox,assembleSupportedBox,dite_eq_right hp,dite_eq_right (mt (h i j).mp hp)]
  unfold supportedBoxLaw
  rw [Measure.map_map hT (continuous_assembleSupportedBox P).measurable,he,
    ← Measure.map_map (continuous_assembleSupportedBox P).measurable hF.measurable,hF.map_eq]

theorem adjacent_iff_add_one [NeZero ℓ] (a b : Fin ℓ) :
    Adjacent a b ↔ a=b ∨ a+1=b ∨ b+1=a := by
  have h (a b : Fin ℓ) : (a.val+1)%ℓ=b.val ↔ a+1=b := by
    constructor
    · intro hab
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,hab]
    · intro hab
      have hv := congrArg Fin.val hab
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod] at hv
      exact hv
  unfold Adjacent
  rw [h,h]

theorem adjacent_rotate_iff [NeZero ℓ] (a b c : Fin ℓ) :
    Adjacent (b+a) (c+a) ↔ Adjacent b c := by
  simp only [adjacent_iff_add_one (b+a) (c+a),adjacent_iff_add_one b c,add_right_cancel_iff]
  rw [show b+a+1=(b+1)+a by abel,show c+a+1=(c+1)+a by abel]
  simp only [add_right_cancel_iff]

def ringBlockRotation (W : ℕ) [NeZero ℓ] (a : Fin ℓ) : Site W ℓ ≃ Site W ℓ :=
  (Equiv.addRight a).prodCongr (Equiv.refl _)

theorem matrixLaw_map_blockRotation (W : ℕ) [NeZero ℓ] (a : Fin ℓ) :
    (matrixLaw W ℓ).map (fun A ↦ A.submatrix (ringBlockRotation W a) (ringBlockRotation W a))=matrixLaw W ℓ :=
  supportedBoxLaw_map_reindex (fun p ↦ Adjacent p.1.1 p.2.1) (ringBlockRotation W a)
    (fun i j ↦ adjacent_rotate_iff a i.1 j.1)

theorem cyclicBlockDistance_rotate [NeZero ℓ] (a b c : Fin ℓ) :
    cyclicBlockDistance (b+a) (c+a)=cyclicBlockDistance b c := by
  unfold cyclicBlockDistance
  rw [show c+a-(b+a)=c-b by abel]

end NHBandPoisson
