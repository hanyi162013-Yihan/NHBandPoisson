module

public import NHBandPoisson.BandMarkedPairFibreDensity
public import NHBandPoisson.BandPairFibreHolomorphicWeight
public import NHBandPoisson.BandPairFibreRegularity

/-! Rewriting the restricted chart integrand in its fiber variables. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

noncomputable def bandPinnedPairLine (i : Site W ℓ) (v : PinnedFreeCoordinates i) : BandVector W ℓ :=
  pinnedVector i ((pinnedSpectralCoordinate i).symm (0,v))

theorem bandPinnedPairLine_at_pin (i : Site W ℓ) (v : PinnedFreeCoordinates i) :
    bandPinnedPairLine i v i=1 := pinnedVector_at_pin i _

theorem pinnedVector_pinnedSpectralCoordinate_symm (i : Site W ℓ) (z : ℂ) (v : PinnedFreeCoordinates i) :
    pinnedVector i ((pinnedSpectralCoordinate i).symm (z,v))=bandPinnedPairLine i v := by
  rw [pinnedSpectralCoordinate_symm_eq_update,pinnedVector_update_at_pin]
  rfl

theorem bandMarkedPairChartWeight_gapCoordinates_symm (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (z g : ℂ) (u : BandPairLineCoordinates i) (b : BandPairFreeRows q) :
    bandMarkedPairChartWeight q i a ((bandPairGapCoordinates q i).symm ((z,g),(u,b))) =
      bandPairFibreWeight q i a (bandPinnedPairLine i u.1) (bandPinnedPairLine i u.2) z g b := by
  let x := (pinnedSpectralCoordinate i).symm (z,u.1)
  let y := (pinnedSpectralCoordinate i).symm (z+g,u.2)
  let v := bandPinnedPairLine i u.1
  let w := bandPinnedPairLine i u.2
  let A := bandPairChartMatrix q v w z (z+g) b
  have hx : x i=z := pinnedSpectralCoordinate_symm_pin i z u.1
  have hy : y i=z+g := pinnedSpectralCoordinate_symm_pin i (z+g) u.2
  have hv : pinnedVector i x=v := pinnedVector_pinnedSpectralCoordinate_symm i z u.1
  have hw : pinnedVector i y=w := pinnedVector_pinnedSpectralCoordinate_symm i (z+g) u.2
  have hA : bandPinnedPairMatrix q i ((x,y),b)=A := by
    change bandPairChartMatrix q (pinnedVector i x) (pinnedVector i y) (x i) (y i) b=A
    rw [hx,hy,hv,hw]
  have hJac : pinnedResidualJacobianMatrix A i y=bandPairFibreJacobian i A (z+g) w := by
    rw [← hy,← hw,bandPairFibreJacobian_pinnedVector]
  change bandMarkedPairChartWeight q i a ((x,y),b)=_
  unfold bandMarkedPairChartWeight
  dsimp only
  rw [hA,hx,hv,hw,hJac]
  rfl

private theorem charpoly_isRoot_of_mulVec_eq {A : BandMatrix W ℓ} {z : ℂ} {v : BandVector W ℓ}
    (hv : v≠0) (hE : A *ᵥ v=z • v) : A.charpoly.IsRoot z := by
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin z).mp
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hE,hv⟩)
  simpa only [Matrix.charpoly_mulVecLin] using h

theorem mem_bandPairChartRegularDomain_gapCoordinates_iff (q : BandPairPivots Spt W)
    (i : Site W ℓ) (z g : ℂ) (u : BandPairLineCoordinates i) (b : BandPairFreeRows q) :
    (bandPairGapCoordinates q i).symm ((z,g),(u,b))∈bandPairChartRegularDomain q i ↔
      let v := bandPinnedPairLine i u.1
      let w := bandPinnedPairLine i u.2
      (v,w)∈bandPairChosenChart q ∧ g≠0 ∧ BandPairFibreRegular q v w g (z,b) := by
  let x := (pinnedSpectralCoordinate i).symm (z,u.1)
  let y := (pinnedSpectralCoordinate i).symm (z+g,u.2)
  let v := bandPinnedPairLine i u.1
  let w := bandPinnedPairLine i u.2
  let A := bandPairChartMatrix q v w z (z+g) b
  have hx : x i=z := pinnedSpectralCoordinate_symm_pin i z u.1
  have hy : y i=z+g := pinnedSpectralCoordinate_symm_pin i (z+g) u.2
  have hv : pinnedVector i x=v := pinnedVector_pinnedSpectralCoordinate_symm i z u.1
  have hw : pinnedVector i y=w := pinnedVector_pinnedSpectralCoordinate_symm i (z+g) u.2
  have hA : bandPinnedPairMatrix q i ((x,y),b)=A := by
    change bandPairChartMatrix q (pinnedVector i x) (pinnedVector i y) (x i) (y i) b=A
    rw [hx,hy,hv,hw]
  have hV : bandPinnedPairVector i (x,y)=(v,w) := Prod.ext hv hw
  change (bandPinnedPairVector i (x,y)∈bandPairChosenChart q ∧ x i≠y i ∧
      (x i,bandPinnedPairMatrix q i ((x,y),b))∈boxSpectralRegularSet W ℓ ∧
      (y i,bandPinnedPairMatrix q i ((x,y),b))∈boxSpectralRegularSet W ℓ) ↔ _
  rw [hV,hA,hx,hy]
  have hShift : z≠z+g ↔ g≠0 := by
    constructor
    · intro h hg
      exact h (by rw [hg,add_zero])
    · intro h hg
      apply h
      exact add_left_cancel (hg.symm.trans (add_zero z).symm)
  rw [hShift]
  constructor
  · rintro ⟨hq,hg,h1,h2⟩
    exact ⟨hq,hg,h1.1,fun r ↦
      ⟨(eval_principalMinor_charpoly_ne_zero_iff A r z).mp (h1.2.2 r),
        (eval_principalMinor_charpoly_ne_zero_iff A r (z+g)).mp (h2.2.2 r)⟩⟩
  · rintro ⟨hq,hg,hS,hM⟩
    have hLines := bandPairChartMatrix_eigenlines q v w z (z+g) b hq.1
    have hv₀ : v≠0 := fun h ↦ (zero_ne_one : (0:ℂ)≠1)
      ((congrFun h i).symm.trans (bandPinnedPairLine_at_pin i u.1))
    have hw₀ : w≠0 := fun h ↦ (zero_ne_one : (0:ℂ)≠1)
      ((congrFun h i).symm.trans (bandPinnedPairLine_at_pin i u.2))
    exact ⟨hq,hg,⟨hS,charpoly_isRoot_of_mulVec_eq hv₀ hLines.1,fun r ↦
      (eval_principalMinor_charpoly_ne_zero_iff A r z).mpr (hM r).1⟩,
      ⟨hS,charpoly_isRoot_of_mulVec_eq hw₀ hLines.2,fun r ↦
        (eval_principalMinor_charpoly_ne_zero_iff A r (z+g)).mpr (hM r).2⟩⟩

end NHBandPoisson
