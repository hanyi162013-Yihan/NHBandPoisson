module

public import NHBandPoisson.BandPairChartMeasurability
public import NHBandPoisson.BandPairEigenlineCoordinates
public import NHBandPoisson.BandPairGaussianDensity

/-! Measurable labelled branches of the two-line chart and their
inverse in the independent Gaussian matrix coordinates. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

def bandPairOutputMatrix (q : BandPairPivots G W) (x : BandPairChartCoordinates q) :
    BandMatrix W ℓ :=
  assembleBandPairRows G (bandPairJoinRows q x)

theorem bandPairOutputMatrix_supported (q : BandPairPivots G W) (x : BandPairChartCoordinates q)
    (a b : Site W ℓ) (h : ¬ G.adjacent a.1 b.1) :
    bandPairOutputMatrix q x a b=0 := by
  simp only [bandPairOutputMatrix,assembleBandPairRows,dite_eq_right h]

theorem measurable_bandPairOutputMatrix (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) :
    Measurable (bandPairOutputMatrix q) := by
  let E := bandPairSplitRowsEquiv q hq
  have hJoin : bandPairJoinRows q=E.symm := by
    funext y
    apply E.injective
    change bandPairSplitRows q (bandPairJoinRows q y)=E (E.symm y)
    rw [bandPairSplitRows_joinRows q hq,ContinuousLinearEquiv.apply_symm_apply]
  unfold bandPairOutputMatrix
  rw [hJoin]
  exact (continuous_assembleBandPairRows G).measurable.comp E.symm.continuous.measurable

theorem bandPairOutputMatrix_chart (q : BandPairPivots G W) (i : Site W ℓ)
    (x : BandPairChartCoordinates q) :
    bandPairOutputMatrix q (bandPinnedPairChart q i x)=bandPinnedPairMatrix q i x :=
  congrArg (assembleBandPairRows G) (bandPairJoinRows_splitRows q _)

theorem bandPairChartFreeRows_outputMatrix (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) (x : BandPairChartCoordinates q) :
    bandPairChartFreeRows q (bandPairOutputMatrix q x)=x.2 := by
  have h (r : Site W ℓ) (j : BandPairFreeLabel q r) :
      bandPairOutputMatrix q x r j.val.val=bandPairJoinRows q x r j.val := by
    simp only [bandPairOutputMatrix,assembleBandPairRows,dite_eq_left j.val.property]
  funext r j
  change bandPairOutputMatrix q x r j.val.val=x.2 r j
  rw [h]
  exact congrFun (congrFun (congrArg Prod.snd (bandPairSplitRows_joinRows q hq x)) r) j

def bandPairMatrixGoodSet (q : BandPairPivots G W) (i : Site W ℓ) (j k : PairEigenLabel W ℓ) :
    Set (BandMatrix W ℓ) :=
  {A | bandPinnedPairVector i (pinnedIndexedPair i j k A)∈bandPairChosenChart q ∧
    (orderedEigenvalues A j,A)∈boxSpectralRegularSet W ℓ ∧
    (orderedEigenvalues A k,A)∈boxSpectralRegularSet W ℓ}

theorem measurableSet_bandPairMatrixGoodSet (q : BandPairPivots G W) (i : Site W ℓ)
    (j k : PairEigenLabel W ℓ) : MeasurableSet (bandPairMatrixGoodSet q i j k) := by
  have hReg (d : PairEigenLabel W ℓ) :
      MeasurableSet {A : BandMatrix W ℓ | (orderedEigenvalues A d,A)∈boxSpectralRegularSet W ℓ} :=
    (measurableSet_boxSpectralRegularSet W ℓ).preimage
      ((measurable_orderedEigenvalues.eval (a := d)).prodMk measurable_id)
  exact ((measurableSet_bandPairChosenChart q).preimage
    ((continuous_bandPinnedPairVector i).measurable.comp (measurable_pinnedIndexedPair i j k))).inter
      ((hReg j).inter (hReg k))

def bandPairSpectralBranch (q : BandPairPivots G W) (i : Site W ℓ) (j k : PairEigenLabel W ℓ) :
    Set (BandPairChartCoordinates q) :=
  {x | let A := bandPinnedPairMatrix q i x
    bandPinnedPairVector i x.1∈bandPairChosenChart q ∧
      (orderedEigenvalues A j,A)∈boxSpectralRegularSet W ℓ ∧
      (orderedEigenvalues A k,A)∈boxSpectralRegularSet W ℓ ∧
      orderedEigenvalues A j=x.1.1 i ∧ orderedEigenvalues A k=x.1.2 i}

theorem measurableSet_bandPairSpectralBranch (q : BandPairPivots G W) (i : Site W ℓ)
    (j k : PairEigenLabel W ℓ) : MeasurableSet (bandPairSpectralBranch q i j k) := by
  let A := bandPinnedPairMatrix q i
  have hA : Measurable A := measurable_bandPinnedPairMatrix q i
  have hZ (d : PairEigenLabel W ℓ) : Measurable (fun x ↦ orderedEigenvalues (A x) d) :=
    (measurable_orderedEigenvalues.eval (a := d)).comp hA
  have hR (d : PairEigenLabel W ℓ) :
      MeasurableSet {x | (orderedEigenvalues (A x) d,A x)∈boxSpectralRegularSet W ℓ} :=
    (measurableSet_boxSpectralRegularSet W ℓ).preimage ((hZ d).prodMk hA)
  exact ((measurableSet_bandPairChosenChart q).preimage
    ((continuous_bandPinnedPairVector i).measurable.comp measurable_fst)).inter
      ((hR j).inter ((hR k).inter
        ((measurableSet_eq_fun (hZ j) ((measurable_pi_apply i).comp measurable_fst.fst)).inter
          (measurableSet_eq_fun (hZ k) ((measurable_pi_apply i).comp measurable_fst.snd)))))

theorem pinnedIndexedPair_bandPinnedPairMatrix_eq (q : BandPairPivots G W) (i : Site W ℓ)
    {j k : PairEigenLabel W ℓ} {x : BandPairChartCoordinates q}
    (hx : x∈bandPairSpectralBranch q i j k) :
    pinnedIndexedPair i j k (bandPinnedPairMatrix q i x)=x.1 := by
  obtain ⟨hQ,hJ,hK,hz,hw⟩ := hx
  have hE := bandPairChartMatrix_eigenlines q (pinnedVector i x.1.1) (pinnedVector i x.1.2)
    (x.1.1 i) (x.1.2 i) x.2 hQ.1
  exact Prod.ext (indexedPinnedCoordinates_eq_of_regular _ i j hJ _ hz hE.1)
    (indexedPinnedCoordinates_eq_of_regular _ i k hK _ hw hE.2)

theorem bandPinnedPairChart_injOn_spectralBranch (q : BandPairPivots G W) (i : Site W ℓ)
    (j k : PairEigenLabel W ℓ) :
    InjOn (bandPinnedPairChart q i) (bandPairSpectralBranch q i j k) := by
  intro x hx y hy h
  have hA : bandPinnedPairMatrix q i x=bandPinnedPairMatrix q i y := by
    rw [← bandPairOutputMatrix_chart,← bandPairOutputMatrix_chart,h]
  have h₁ : x.1=y.1 :=
    (pinnedIndexedPair_bandPinnedPairMatrix_eq q i hx).symm.trans
      ((congrArg (pinnedIndexedPair i j k) hA).trans (pinnedIndexedPair_bandPinnedPairMatrix_eq q i hy))
  have h₂ : x.2=y.2 := (bandPinnedPairChart_free q i x).symm.trans
    ((congrArg Prod.snd h).trans (bandPinnedPairChart_free q i y))
  exact Prod.ext h₁ h₂

set_option maxHeartbeats 1900000 in
theorem image_bandPairSpectralBranch (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) (i : Site W ℓ) (j k : PairEigenLabel W ℓ) :
    bandPinnedPairChart q i '' bandPairSpectralBranch q i j k =
      bandPairOutputMatrix q ⁻¹' bandPairMatrixGoodSet q i j k := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hP := pinnedIndexedPair_bandPinnedPairMatrix_eq q i hx
    obtain ⟨hQ,hJ,hK,_,_⟩ := hx
    change bandPairOutputMatrix q (bandPinnedPairChart q i x)∈bandPairMatrixGoodSet q i j k
    rw [bandPairOutputMatrix_chart]
    exact ⟨hP ▸ hQ,hJ,hK⟩
  · intro hy
    let A := bandPairOutputMatrix q y
    let p := pinnedIndexedPair i j k A
    let x : BandPairChartCoordinates q := (p,y.2)
    have hGood : A∈bandPairMatrixGoodSet q i j k := hy
    obtain ⟨hQ,hJ,hK⟩ := hGood
    have hFirst := (indexedPinnedCoordinates_spec_of_regular A i j hJ).2
    have hSecond := (indexedPinnedCoordinates_spec_of_regular A i k hK).2
    have hA : bandPinnedPairMatrix q i x=A := by
      change bandPairChartMatrix q (pinnedVector i p.1) (pinnedVector i p.2) (p.1 i) (p.2 i) y.2=A
      rw [← bandPairChartFreeRows_outputMatrix q hq y]
      exact bandPairChartMatrix_recovers q hQ.1 (bandPairOutputMatrix_supported q y) hFirst hSecond
    have hx : x∈bandPairSpectralBranch q i j k := by
      change bandPinnedPairVector i p∈bandPairChosenChart q ∧
        (orderedEigenvalues (bandPinnedPairMatrix q i x) j,bandPinnedPairMatrix q i x)∈boxSpectralRegularSet W ℓ ∧
        (orderedEigenvalues (bandPinnedPairMatrix q i x) k,bandPinnedPairMatrix q i x)∈boxSpectralRegularSet W ℓ ∧
        orderedEigenvalues (bandPinnedPairMatrix q i x) j=p.1 i ∧
        orderedEigenvalues (bandPinnedPairMatrix q i x) k=p.2 i
      rw [hA]
      exact ⟨hQ,hJ,hK,(pinnedCoordinates_at_pin i (indexedRightEigenpair j A)).symm,
        (pinnedCoordinates_at_pin i (indexedRightEigenpair k A)).symm⟩
    refine ⟨x,hx,?_⟩
    have hRows : bandPinnedPairChartRows q i x=bandPairJoinRows q y := by
      funext r c
      have he := congrArg (fun B : BandMatrix W ℓ ↦ B r c.val) hA
      simpa only [bandPinnedPairMatrix,A,bandPairOutputMatrix,assembleBandPairRows,dite_eq_left c.property] using he
    rw [bandPinnedPairChart,hRows,bandPairSplitRows_joinRows q hq]

end NHBandPoisson
