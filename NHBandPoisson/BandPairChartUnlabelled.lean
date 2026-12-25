module

public import NHBandPoisson.BandMarkedPairChartIntegral

/-! Remove the spectral labels from the marked pair chart formula. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

def bandPairChartRegularDomain (q : BandPairPivots Spt W) (i : Site W ℓ) :
    Set (BandPairChartCoordinates q) :=
  {x | let A := bandPinnedPairMatrix q i x
    bandPinnedPairVector i x.1∈bandPairChosenChart q ∧
      x.1.1 i≠x.1.2 i ∧
      (x.1.1 i,A)∈boxSpectralRegularSet W ℓ ∧ (x.1.2 i,A)∈boxSpectralRegularSet W ℓ}

theorem measurableSet_bandPairChartRegularDomain (q : BandPairPivots Spt W)
    (i : Site W ℓ) : MeasurableSet (bandPairChartRegularDomain q i) := by
  let A := bandPinnedPairMatrix q i
  let f (x : BandPairChartCoordinates q) := x.1.1 i
  let g (x : BandPairChartCoordinates q) := x.1.2 i
  have hf : Measurable f := (measurable_pi_apply i).comp measurable_fst.fst
  have hg : Measurable g := (measurable_pi_apply i).comp measurable_fst.snd
  have hA : Measurable A := measurable_bandPinnedPairMatrix q i
  let R := boxSpectralRegularSet W ℓ
  have hR : MeasurableSet R := measurableSet_boxSpectralRegularSet W ℓ
  exact ((measurableSet_bandPairChosenChart q).preimage
    ((continuous_bandPinnedPairVector i).measurable.comp measurable_fst)).inter
      (((measurableSet_eq_fun hf hg).compl).inter ((hR.preimage (hf.prodMk hA)).inter (hR.preimage (hg.prodMk hA))))

theorem pairSpectralBranch_disjoint (q : BandPairPivots Spt W) (i : Site W ℓ) :
    Pairwise (fun (p p' : PairEigenLabel W ℓ × PairEigenLabel W ℓ) ↦
      Disjoint (bandPairSpectralBranch q i p.1 p.2) (bandPairSpectralBranch q i p'.1 p'.2)) := by
  intro p p' hp
  rw [Set.disjoint_left]
  intro x hx hy
  have hSep := hx.2.1.1
  have hinj := orderedEigenvalues_injective_of_separable hSep
  exact hp (Prod.ext (hinj (hx.2.2.2.1.trans hy.2.2.2.1.symm))
    (hinj (hx.2.2.2.2.trans hy.2.2.2.2.symm)))

theorem bandPairChartRegularDomain_eq_biUnion (q : BandPairPivots Spt W) (i : Site W ℓ) :
    bandPairChartRegularDomain q i =
      ⋃ (p : PairEigenLabel W ℓ × PairEigenLabel W ℓ) (_ : p.1≠p.2), bandPairSpectralBranch q i p.1 p.2 := by
  ext x
  simp only [mem_iUnion]
  let A := bandPinnedPairMatrix q i x
  constructor
  · rintro ⟨hq,hne,h₁,h₂⟩
    obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A _).mp
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr h₁.2.1)
    obtain ⟨k,hk⟩ := (mem_roots_iff_exists_orderedEigenvalues A _).mp
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr h₂.2.1)
    have hjk : j≠k := fun he ↦ hne (hj.symm.trans (he ▸ hk))
    refine ⟨(j,k),hjk,hq,?_,?_,hj,hk⟩
    · exact hj.symm ▸ h₁
    · exact hk.symm ▸ h₂
  · rintro ⟨⟨j,k⟩,hjk,hq,hJ,hK,hj,hk⟩
    have hne := (orderedEigenvalues_injective_of_separable hJ.1).ne hjk
    exact ⟨hq,fun h ↦ hne (hj.trans (h.trans hk.symm)),hj ▸ hJ,hk ▸ hK⟩

private theorem sum_bandPairSpectralBranch_lintegral (q : BandPairPivots Spt W) (i : Site W ℓ)
    (F : BandPairChartCoordinates q → ℝ≥0∞) :
    (∑ j : PairEigenLabel W ℓ, ∑ k : PairEigenLabel W ℓ, if j=k then 0 else
      ∫⁻ x in bandPairSpectralBranch q i j k, F x) =
      ∫⁻ x in bandPairChartRegularDomain q i, F x := by
  classical
  let I := PairEigenLabel W ℓ × PairEigenLabel W ℓ
  let s := Finset.univ.filter (fun p : I ↦ p.1≠p.2)
  let B (p : I) := bandPairSpectralBranch q i p.1 p.2
  have h := lintegral_biUnion_finset (μ := (volume : Measure (BandPairChartCoordinates q)))
    (s := s) (t := B) ((pairSpectralBranch_disjoint q i).set_pairwise _)
    (fun p _ ↦ measurableSet_bandPairSpectralBranch q i p.1 p.2) F
  have hU : bandPairChartRegularDomain q i=⋃ p ∈ s, B p := by
    rw [bandPairChartRegularDomain_eq_biUnion]
    ext x
    simp only [mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and,B,s]
    rfl
  rw [hU,h,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hjk : j=k <;> simp [B,hjk]

set_option maxHeartbeats 1200000 in
theorem lintegral_bandRowPairGapMeasure_eq_regularCharts (Spt : BandPairSupport ℓ) (hW : 0<W) (hReg : BandPairRegularLaw Spt W)
    (i a : Site W ℓ) {H : ℂ × ℂ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ y, H y ∂bandRowPairGapMeasure Spt a)=
      ∑ q : BandAdmissiblePairPivots Spt W,
        (∫⁻ x in bandPairChartRegularDomain q.val i,
          bandMarkedPairChartWeight q.val i a x*H (x.1.1 i,x.1.2 i-x.1.1 i)) := by
  classical
  let Q := BandAdmissiblePairPivots Spt W
  let K (q : Q) (j k : PairEigenLabel W ℓ) :=
    ∫⁻ x in bandPairSpectralBranch q.val i j k,
      bandMarkedPairChartWeight q.val i a x*H (x.1.1 i,x.1.2 i-x.1.1 i)
  rw [lintegral_bandRowPairGapMeasure_eq_markedCharts Spt hW hReg i a hH]
  change (∑ j, ∑ k, if j=k then 0 else ∑ q : Q, K q j k)=_
  have hSplit (j k : PairEigenLabel W ℓ) :
      (if j=k then 0 else ∑ q : Q, K q j k) =
        ∑ q : Q, if j=k then 0 else K q j k := by
    by_cases h : j=k <;> simp [h]
  simp_rw [hSplit]
  have hComm (j : PairEigenLabel W ℓ) :
      (∑ k : PairEigenLabel W ℓ, ∑ q : Q, if j=k then 0 else K q j k) =
        ∑ q : Q, ∑ k : PairEigenLabel W ℓ, if j=k then 0 else K q j k := Finset.sum_comm
  simp_rw [hComm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  exact sum_bandPairSpectralBranch_lintegral q.val i (fun x ↦
    bandMarkedPairChartWeight q.val i a x*H (x.1.1 i,x.1.2 i-x.1.1 i))

end NHBandPoisson
