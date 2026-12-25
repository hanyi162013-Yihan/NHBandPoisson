module

public import NHBandPoisson.ProjectiveBranchInverse
public import NHBandPoisson.GaussianPinnedSpectralRegularity

/-! Pinned coordinates of an ordered regular eigenpair. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem unit_rightEigenpair_coord_ne_zero_of_minor_eval_ne_zero
    {A : BandMatrix W ℓ} {z : ℂ} {v : BandVector W ℓ} {i : Site W ℓ}
    (hM : (principalMinor A i).charpoly.eval z≠0) (hv : totalMass v=1)
    (hE : RightEigenpair A z v) : v i≠0 := by
  intro hi
  let w : DeletedSite i → ℂ := fun j ↦ v j.val
  have he : extendAtZero i w=v := extendAtZero_restrict hi
  have hwn : w≠0 := by
    intro h
    rw [h,show extendAtZero i 0=(0:BandVector W ℓ) by funext j; simp [extendAtZero]] at he
    rw [← he] at hv
    simp [totalMass,blockMass] at hv
  have hEig : Module.End.HasEigenvector (principalMinor A i).mulVecLin z w := by
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_,hwn⟩
    funext j
    change (principalMinor A i *ᵥ w) j=z*v j.val
    rw [principalMinor_mulVec,he]
    exact congrFun hE j.val
  apply hM
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly (principalMinor A i).mulVecLin z).1
    (Module.End.hasEigenvalue_of_hasEigenvector hEig)
  have hroot' : (principalMinor A i).charpoly.IsRoot z := by
    simpa only [Matrix.charpoly_mulVecLin] using hroot
  exact hroot' 

theorem indexedPinnedCoordinates_spec_of_regular
    (A : BandMatrix W ℓ) (i : Site W ℓ) (j : Fin (Fintype.card (Site W ℓ)))
    (hReg : (orderedEigenvalues A j,A)∈boxSpectralRegularSet W ℓ) :
    let x := pinnedCoordinates i (indexedRightEigenpair j A)
    x∈pinnedDomain i ∧ RightEigenpair A (x i) (pinnedVector i x) := by
  let x := pinnedCoordinates i (indexedRightEigenpair j A)
  let z := orderedEigenvalues A j
  obtain ⟨v,hv,he,hP⟩ := orderedRightLine_spec hReg.1 j
  have hC (k : Site W ℓ) : v k≠0 :=
    unit_rightEigenpair_coord_ne_zero_of_minor_eval_ne_zero (hReg.2.2 k) hv he
  have hV : pinnedVector i x=(v i)⁻¹ • v := by
    change pinnedVector i (pinnedCoordinates i (z,orderedRightLine A j))=_
    rw [hP,pinnedVector_of_coordinates i z (hC i)]
  have hzi : x i=z := pinnedCoordinates_at_pin i _
  constructor
  · intro k
    rw [hV]
    exact mul_ne_zero (inv_ne_zero (hC i)) (hC k)
  · change RightEigenpair A (x i) (pinnedVector i x)
    rw [hzi,hV]
    change A *ᵥ ((v i)⁻¹ • v)=z • ((v i)⁻¹ • v)
    rw [Matrix.mulVec_smul,show A *ᵥ v=z • v from he,smul_comm]

theorem indexedPinnedCoordinates_eq_of_regular
    (A : BandMatrix W ℓ) (i : Site W ℓ) (j : Fin (Fintype.card (Site W ℓ)))
    (hReg : (orderedEigenvalues A j,A)∈boxSpectralRegularSet W ℓ)
    (x : BandVector W ℓ) (hx : orderedEigenvalues A j=x i)
    (h : RightEigenpair A (x i) (pinnedVector i x)) :
    pinnedCoordinates i (indexedRightEigenpair j A)=x := by
  let y := pinnedCoordinates i (indexedRightEigenpair j A)
  have hy : y i=x i := (pinnedCoordinates_at_pin i _).trans hx
  have hY := (indexedPinnedCoordinates_spec_of_regular A i j hReg).2
  change RightEigenpair A (y i) (pinnedVector i y) at hY
  rw [hy] at hY
  have hxv : pinnedVector i x≠0 := by
    intro he
    have h1 := congrFun he i
    simpa using h1
  obtain ⟨c,hc⟩ := rightEigenpair_eq_smul_of_separable hReg.1 hxv h hY
  have hc₁ : c=1 := by
    simpa only [Pi.smul_apply,smul_eq_mul,pinnedVector_at_pin,mul_one] using congrFun hc i
  rw [hc₁,one_smul] at hc
  funext k
  by_cases hk : k=i
  · subst k
    exact hy
  · simpa only [pinnedVector,ite_eq_right hk] using (congrFun hc k).symm

abbrev PairEigenLabel (W ℓ : ℕ) := Fin (Fintype.card (Site W ℓ))

noncomputable def pinnedIndexedPair (i : Site W ℓ) (j k : PairEigenLabel W ℓ)
    (A : BandMatrix W ℓ) : BandVector W ℓ × BandVector W ℓ :=
  (pinnedCoordinates i (indexedRightEigenpair j A),pinnedCoordinates i (indexedRightEigenpair k A))

theorem measurable_pinnedIndexedPair (i : Site W ℓ) (j k : PairEigenLabel W ℓ) :
    Measurable (pinnedIndexedPair i j k) :=
  ((measurable_pinnedCoordinates i).comp (measurable_indexedRightEigenpair j)).prodMk
    ((measurable_pinnedCoordinates i).comp (measurable_indexedRightEigenpair k))

noncomputable def pairGapPoint (j k : PairEigenLabel W ℓ) (A : BandMatrix W ℓ) : ℂ × ℂ :=
  (orderedEigenvalues A j,orderedEigenvalues A k-orderedEigenvalues A j)

theorem measurable_pairGapPoint (j k : PairEigenLabel W ℓ) :
    Measurable (pairGapPoint j k) := by
  have hj := measurable_orderedEigenvalues (ι := Site W ℓ) |>.eval (a := j)
  have hk := measurable_orderedEigenvalues (ι := Site W ℓ) |>.eval (a := k)
  exact hj.prodMk (hk.sub hj)

end NHBandPoisson
