module

public import NHBandPoisson.PinnedIntervalCandidateIdentity

/-! The left pin vector depends linearly on the conditioned row
through the minor Green function. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ r : ℕ}

noncomputable def pinnedLeftFromRow (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ)
    (b : Site W ℓ → ℂ) (x : Site W ℓ) : ℂ :=
  if h : x=a then 1 else -(∑ y : DeletedSite a, b y.val*boxMinorGreenEntry z a y ⟨x,h⟩ A)

@[simp] theorem pinnedLeftFromRow_at_pin (A : BandMatrix W ℓ) (z : ℂ)
    (a : Site W ℓ) (b : Site W ℓ → ℂ) : pinnedLeftFromRow A z a b a=1 := by
  rw [pinnedLeftFromRow,dite_eq_left rfl]

theorem pinnedLeftFromRow_apply (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ)
    (b : Site W ℓ → ℂ) (x : DeletedSite a) :
    pinnedLeftFromRow A z a b x.val =
      -(∑ y : DeletedSite a, b y.val*boxMinorGreenEntry z a y x A) := by
  rw [pinnedLeftFromRow,dite_eq_right x.property]

theorem principalMinor_shifted_updateRow (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (b : Site W ℓ → ℂ) :
    principalMinor (shiftedBandMatrix (A.updateRow a b) z) a=principalMinor (shiftedBandMatrix A z) a := by
  ext i j
  change (A.updateRow a b) i.val j.val-(z • (1 : BandMatrix W ℓ)) i.val j.val =
    A i.val j.val-(z • (1 : BandMatrix W ℓ)) i.val j.val
  rw [Matrix.updateRow_ne i.property]

theorem pinnedLeftFromRow_eq_transpose_candidate (A : BandMatrix W ℓ) (z : ℂ) (a x : Site W ℓ)
    (b : Site W ℓ → ℂ) :
    pinnedLeftFromRow A z a b x=pinnedRowCandidate (A.updateRow a b)ᵀ z a x := by
  by_cases hx : x=a
  · subst x
    rw [pinnedLeftFromRow_at_pin,pinnedRowCandidate_at_pin]
  · let u : DeletedSite a := ⟨x,hx⟩
    let B := A.updateRow a b
    change pinnedLeftFromRow A z a b u.val=pinnedRowCandidate Bᵀ z a u.val
    rw [pinnedLeftFromRow_apply,pinnedRowCandidate_apply_eq_sum]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro y _
    have hy : Bᵀ y.val a=b y.val := by
      change (A.updateRow a b) a y.val=b y.val
      rw [Matrix.updateRow_self]
    have he : boxMinorGreenEntry z a y u B=boxMinorGreenEntry z a y u A := by
      unfold boxMinorGreenEntry B
      rw [principalMinor_shifted_updateRow]
    change b y.val*boxMinorGreenEntry z a y u A=boxMinorGreenEntry z a u y Bᵀ*Bᵀ y.val a
    rw [hy,boxMinorGreenEntry_transpose,he,mul_comm]

theorem pinnedLeftFromRow_intervalDifference_eq_sum
    (e : Site W r ↪ Site W ℓ) (A : BandMatrix W ℓ) (z : ℂ)
    (a : Site W r) (x : DeletedSite a) (b : Site W ℓ → ℂ) (bSub : Site W r → ℂ)
    (hOutside : ∀ v : RestrictionExterior e, b v.val=0) :
    pinnedLeftFromRow A z (e a) b (e x.val) -
      pinnedLeftFromRow (A.submatrix e e) z a bSub x.val =
      -(∑ y : DeletedSite a, ((b (e y.val)-bSub y.val) *
          boxMinorGreenEntry z (e a) (restrictionOmitEmbedding e a y) (restrictionOmitEmbedding e a x) A +
        bSub y.val * boxIntervalMinorGreenDifference e z a y x A)) := by
  let E := restrictionOmitEmbedding e a
  let F (y : DeletedSite (e a)) := b y.val*boxMinorGreenEntry z (e a) y (E x) A
  let G (y : DeletedSite a) := bSub y.val*boxMinorGreenEntry z a y x (A.submatrix e e)
  have hF : ∀ y, y∉Set.range E → F y=0 := by
    intro y hy
    let v : RestrictionExterior E := ⟨y,hy⟩
    have h0 := hOutside (restrictionOmitExteriorEquiv e a v)
    change b y.val=0 at h0
    simp only [F,h0,zero_mul]
  have hBig : pinnedLeftFromRow A z (e a) b (e x.val) = -(∑ y : DeletedSite a, F (E y)) := by
    have h := pinnedLeftFromRow_apply A z (e a) b (E x)
    change pinnedLeftFromRow A z (e a) b (e x.val) = -(∑ y : DeletedSite (e a), F y) at h
    rw [h,sum_eq_sum_embedding_of_zero_outside E F hF]
  have hSmall : pinnedLeftFromRow (A.submatrix e e) z a bSub x.val = -(∑ y : DeletedSite a, G y) :=
    pinnedLeftFromRow_apply (A.submatrix e e) z a bSub x
  rw [hBig,hSmall,
    show -(∑ y, F (E y)) - -(∑ y, G y) = -((∑ y, F (E y)) - (∑ y, G y)) by abel,
    ← Finset.sum_sub_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro y _
  unfold F G boxIntervalMinorGreenDifference
  change b (e y.val)*boxMinorGreenEntry z (e a) (E y) (E x) A -
      bSub y.val*boxMinorGreenEntry z a y x (A.submatrix e e) =
    (b (e y.val)-bSub y.val)*boxMinorGreenEntry z (e a) (E y) (E x) A +
      bSub y.val*(boxMinorGreenEntry z (e a) (E y) (E x) A -
        boxMinorGreenEntry z a y x (A.submatrix e e))
  ring

end NHBandPoisson
