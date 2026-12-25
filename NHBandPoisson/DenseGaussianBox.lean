module

public import NHBandPoisson.OpenResolventShortInterval

/-! A full independent Gaussian block with variance parameter independent
of its size, including the shortened diagonal block of a principal minor. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

abbrev fullBoxSupport (d ℓ : ℕ) : BoxEntrySupport d ℓ := fun _ ↦ True

def assembleDenseBox {d ℓ : ℕ} (x : SupportedBoxEntry (fullBoxSupport d ℓ) → ℂ) : BandMatrix d ℓ :=
  fun i j ↦ x ⟨(i,j),trivial⟩

theorem continuous_assembleDenseBox (d ℓ : ℕ) :
    Continuous (assembleDenseBox (d := d) (ℓ := ℓ)) :=
  continuous_matrix fun i j ↦ continuous_apply (⟨(i,j),trivial⟩ : SupportedBoxEntry (fullBoxSupport d ℓ))

noncomputable def denseBoxLaw (w d ℓ : ℕ) : Measure (BandMatrix d ℓ) :=
  (Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport d ℓ) ↦ entryLaw w)).map assembleDenseBox

instance (w d ℓ : ℕ) : IsProbabilityMeasure (denseBoxLaw w d ℓ) := by
  unfold denseBoxLaw
  infer_instance

theorem denseBoxLaw_eq_map_splitBoxRow (w d ℓ : ℕ) (i : Site d ℓ) :
    denseBoxLaw w d ℓ =
      ((Measure.pi (fun _ : BoxRowExterior (fullBoxSupport d ℓ) i ↦ entryLaw w)).prod
        (Measure.pi (fun _ : BoxRowColumns (fullBoxSupport d ℓ) i ↦ entryLaw w))).map
          (assembleSplitBoxRow (fullBoxSupport d ℓ) i) := by
  let P := fullBoxSupport d ℓ
  have h : assembleSplitBoxRow P i ∘ splitBoxRow P i = (assembleDenseBox (d := d) (ℓ := ℓ)) := by
    funext x j k
    change assembleSplitBoxRow P i (splitBoxRow P i x) j k=_
    rw [assembleSplitBoxRow_splitBoxRow]
    rfl
  unfold denseBoxLaw
  rw [← h,← Measure.map_map (continuous_assembleSplitBoxRow P i).measurable
    (splitBoxRow P i).measurable,map_splitBoxRow_of_measure]

theorem ae_denseBoxExterior_shiftedMinor_ne_zero {w d ℓ : ℕ} (hw : 0<w) (i : Site d ℓ)
    (M : BandMatrix d ℓ) :
    ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior (fullBoxSupport d ℓ) i ↦ entryLaw w),
      (principalMinor (M+assembleBoxRowExterior (fullBoxSupport d ℓ) i x) i).det≠0 := by
  let P := fullBoxSupport d ℓ
  let E := BoxRowExterior P i
  let : NullSingletonClass (entryLaw w) := entryLaw_nullSingletonClass hw
  let Q : Matrix (DeletedSite i) (DeletedSite i) (MvPolynomial E ℂ) := fun j k ↦
    MvPolynomial.C (M j.val k.val)+MvPolynomial.X ⟨⟨(j.val,k.val),trivial⟩,j.property⟩
  let p : MvPolynomial E ℂ := Q.det
  have hEval (x : E → ℂ) : MvPolynomial.eval x p =
      (principalMinor (M+assembleBoxRowExterior P i x) i).det := by
    unfold p
    rw [RingHom.map_det]
    congr 1
    ext j k
    change MvPolynomial.eval x (Q j k) = _
    simp [Q,principalMinor,assembleBoxRowExterior,P,fullBoxSupport,j.property]
  let x (j : E) := (1 : BandMatrix d ℓ) j.val.val.1 j.val.val.2-M j.val.val.1 j.val.val.2
  have hRealize : principalMinor (M+assembleBoxRowExterior P i x) i=1 := by
    ext j k
    simp [principalMinor,assembleBoxRowExterior,P,fullBoxSupport,j.property,x,Matrix.one_apply,Subtype.val_injective.eq_iff]
  have hp : p≠0 := by
    intro hp
    have h := hEval x
    rw [hp,map_zero,hRealize,Matrix.det_one] at h
    exact zero_ne_one h
  filter_upwards [ae_eval_ne_zero_pi (entryLaw w) p hp] with x hx
  change MvPolynomial.eval x p≠0 at hx
  rwa [hEval] at hx

end NHBandPoisson
