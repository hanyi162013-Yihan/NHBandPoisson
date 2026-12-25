module

public import NHBandPoisson.BoxIntervalMinorLocality

/-! The difference of pinned right vectors is the minor Green
difference applied to the shared incident column. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem sum_eq_sum_embedding_of_zero_outside {I J R : Type*}
    [Fintype I] [Fintype J] [AddCommMonoid R] (e : J ↪ I) (F : I → R)
    (hF : ∀ i, i∉Set.range e → F i=0) :
    (∑ i, F i) = ∑ j, F (e j) := by
  classical
  calc
    _ = ∑ i ∈ (Finset.univ : Finset J).map e, F i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact hF i (fun ⟨j,hj⟩ ↦ hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩))
    _ = _ := Finset.sum_map Finset.univ e F

theorem measurable_pinnedRowCandidate_value (z : ℂ) (a x : Site W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ pinnedRowCandidate A z a x) := by
  by_cases hx : x=a
  · subst x
    simp only [pinnedRowCandidate_at_pin]
    exact measurable_const
  · let u : DeletedSite a := ⟨x,hx⟩
    change Measurable (fun A : BandMatrix W ℓ ↦ pinnedRowCandidate A z a u.val)
    simp_rw [pinnedRowCandidate_apply_eq_sum]
    apply Measurable.neg
    exact Finset.measurable_fun_sum _ fun v _ ↦
      (measurable_boxMinorGreenEntry z a u v).mul (measurable_id.eval_matrix (i := v.val) (j := a))

noncomputable def boxIntervalPinnedCandidateDifference (e : Site W r ↪ Site W ℓ)
    (z : ℂ) (a x : Site W r) (A : BandMatrix W ℓ) : ℂ :=
  pinnedRowCandidate A z (e a) (e x) - pinnedRowCandidate (A.submatrix e e) z a x

theorem measurable_boxIntervalPinnedCandidateDifference (e : Site W r ↪ Site W ℓ)
    (z : ℂ) (a x : Site W r) : Measurable (boxIntervalPinnedCandidateDifference e z a x) :=
  (measurable_pinnedRowCandidate_value z (e a) (e x)).sub
    ((measurable_pinnedRowCandidate_value z a x).comp (continuous_id.matrix_submatrix e e).measurable)

theorem boxIntervalPinnedCandidateDifference_at_pin (e : Site W r ↪ Site W ℓ)
    (z : ℂ) (a : Site W r) (A : BandMatrix W ℓ) :
    boxIntervalPinnedCandidateDifference e z a a A=0 := by
  simp only [boxIntervalPinnedCandidateDifference,pinnedRowCandidate_at_pin,sub_self]

theorem boxIntervalPinnedCandidateDifference_eq_sum (e : Site W r ↪ Site W ℓ)
    (z : ℂ) (a : Site W r) (x : DeletedSite a) (A : BandMatrix W ℓ)
    (hA : ∀ v : RestrictionExterior e, A v.val (e a)=0) :
    boxIntervalPinnedCandidateDifference e z a x.val A =
      -(∑ y : DeletedSite a, boxIntervalMinorGreenDifference e z a x y A * A (e y.val) (e a)) := by
  let E := restrictionOmitEmbedding e a
  let F (y : DeletedSite (e a)) := boxMinorGreenEntry z (e a) (E x) y A * A y.val (e a)
  let G (y : DeletedSite a) := boxMinorGreenEntry z a x y (A.submatrix e e) * A (e y.val) (e a)
  have hF : ∀ y, y∉Set.range E → F y=0 := by
    intro y hy
    let v : RestrictionExterior E := ⟨y,hy⟩
    have h0 := hA (restrictionOmitExteriorEquiv e a v)
    change A y.val (e a)=0 at h0
    simp only [F,h0,mul_zero]
  have hBig : pinnedRowCandidate A z (e a) (e x.val) = -(∑ y : DeletedSite a, F (E y)) := by
    have h := pinnedRowCandidate_apply_eq_sum A z (e a) (E x)
    change pinnedRowCandidate A z (e a) (e x.val) = -(∑ y : DeletedSite (e a), F y) at h
    rw [h,sum_eq_sum_embedding_of_zero_outside E F hF]
  have hSmall : pinnedRowCandidate (A.submatrix e e) z a x.val = -(∑ y : DeletedSite a, G y) :=
    pinnedRowCandidate_apply_eq_sum (A.submatrix e e) z a x
  rw [boxIntervalPinnedCandidateDifference,hBig,hSmall,
    show -(∑ y, F (E y)) - -(∑ y, G y) = -((∑ y, F (E y)) - (∑ y, G y)) by abel,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  exact (sub_mul _ _ _).symm

end NHBandPoisson
