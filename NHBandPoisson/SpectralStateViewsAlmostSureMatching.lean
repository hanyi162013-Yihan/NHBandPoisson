module

public import NHBandPoisson.PoissonMatchingVagueConvergence
public import NHBandPoisson.BoundedBorelStateViewsCoupling

/-! Expanding-disk matching also applies to finite source windows
whose active labels depend measurably on the observation. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

set_option maxHeartbeats 2300000 in
theorem exists_fullSequenceSpectralStateViewsCoupling_of_diskGridCounts
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] {C : Type*} [Fintype C]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (X : ∀ n,Ω n→C→PlanarVagueMeasure) (hX : ∀ n,Measurable (X n))
    (u : ∀ n,ℕ→Ω n→C→State)
    (hSource : ∀ n k a c,(configuration (u n k a c)).measure=(X n a c).measure.restrict (ball 0 (k:ℝ)))
    (hSourceNull : ∀ n c (B : Set ℂ),MeasurableSet B → volume B=0 →
      ∀ᵐ a ∂μ n,(X n a c).measure B=0)
    (Z : Y→C→PlanarVagueMeasure) (v : ℕ→Y→C→State)
    (hv : ∀ k c,Measurable (fun y ↦ v k y c))
    (hTarget : ∀ k y c,(configuration (v k y c)).measure=(Z y c).measure.restrict (ball 0 (k:ℝ)))
    (hTargetNull : ∀ c (B : Set ℂ),MeasurableSet B → volume B=0 → ∀ᵐ y ∂ν,(Z y c).measure B=0)
    (hVar : ∀ k m : ℕ,0<m → ∀ ε>0,∀ᶠ n in atTop,
      ∀ S : Set (C→Fin (m*m)→ℕ),
        |((μ n).map (fun a c ↦ borelWindowCountVector (diskGridCell k m) (X n a c))).real S-
          (ν.map (fun y c ↦ borelWindowCountVector (diskGridCell k m) (Z y c))).real S|≤ε) :
    ∃ P : Measure ((Y×ℝ)×(∀ n,Ω n)),
      P.map (fun a ↦ a.1.1)=ν ∧
        (∀ n,P.map (fun a ↦ a.2 n)=μ n) ∧
        ∀ᵐ a ∂P,∀ c,Tendsto (fun n ↦ X n (a.2 n) c) atTop (𝓝 (Z a.1.1 c)) := by
  let k (j : ℕ) := j+1
  let U (j : ℕ) := ball (0:ℂ) (k j:ℝ)
  let r (j : ℕ) := (1/2:ℝ)^j
  choose m hm hMesh using fun j ↦ exists_diskGridResolution (k j) (show 0<r j by unfold r; positivity)
  let I (j : ℕ) := Fin (m j*m j)
  let B (j : ℕ) := diskGridCell (k j) (m j)
  let A (j : ℕ) := ⋃ i,B j i
  let f j n (a : Ω n) (c : C) := borelWindowCountVector (B j) (X n a c)
  let g j (y : Y) (c : C) := borelWindowCountVector (B j) (configuration (v (k j) y c))
  have hB j (i : I j) : MeasurableSet (B j i) := measurableSet_diskGridCell _ _ _
  have hSub j (i : I j) : B j i⊆U j := diskGridCell_subset_ball _ _ _
  have hA j : MeasurableSet (A j) := MeasurableSet.iUnion (hB j)
  have hNull j : volume (U j\A j)=0 :=
    (ae_eq_set.mp (iUnion_diskGridCell_ae_eq_ball (k j) (hm j))).2
  have hM j : Measurable (borelWindowCountVector (B j)) :=
    measurable_borelWindowCountVector (hB j) (fun i ↦ isBounded_ball.subset (hSub j i))
  have hf j n : Measurable (f j n) := Measurable.of_eval fun c ↦
    (hM j).comp ((measurable_pi_apply c).comp (hX n))
  have hRead (j : ℕ) {S T : PlanarVagueMeasure} (hST : S.measure=T.measure.restrict (U j)) :
      borelWindowCountVector (B j) S=borelWindowCountVector (B j) T := by
    funext i
    change ⌊(S.measure (B j i)).toReal⌋₊=⌊(T.measure (B j i)).toReal⌋₊
    rw [hST,Measure.restrict_apply (hB j i),inter_eq_left.mpr (hSub j i)]
  have hg j : Measurable (g j) := Measurable.of_eval fun c ↦
    (hM j).comp (continuous_configuration.measurable.comp (hv (k j) c))
  have hModel j : g j=(fun y c ↦ borelWindowCountVector (B j) (Z y c)) := by
    funext y c
    exact hRead j (hTarget (k j) y c)
  obtain ⟨d,hd,P,hP,hMarg,hEq⟩ := exists_fullSequenceCommonUniformLabelCoupling μ ν f g hf hg
    (fun j ↦ by rw [hModel j]; exact hVar (k j) (m j) (hm j))
  have hPt : P.map (fun a ↦ a.1.1)=ν := by
    change P.map (Prod.fst ∘ Prod.fst)=_
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨P,hPt,hMarg,?_⟩
  let p n (a : Ω n) c := u n (k (d n)) a c
  have hSrc : ∀ᵐ a ∂P,∀ n c,∀ i∈Finset.range (p n (a.2 n) c).1,
      ∃ l,(p n (a.2 n) c).2 i∈B (d n) l := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro c
    have hAvoid := hSourceNull n c _ (measurableSet_ball.diff (hA (d n))) (hNull (d n))
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable
      ((hMarg n).symm ▸ ae_stateView_marks_covered_of_restriction (μ n) (fun a ↦ p n a c)
        (fun a ↦ X n a c) (hA (d n)) (fun a ↦ hSource n (k (d n)) a c) hAvoid)
  have hTar : ∀ᵐ a ∂P,∀ (c : C) (j : ℕ),∀ i∈Finset.range (v (k j) a.1.1 c).1,
      ∃ l,(v (k j) a.1.1 c).2 i∈B j l := by
    have hTarLaw : ∀ᵐ y ∂ν,∀ (c : C) (j : ℕ),∀ i∈Finset.range (v (k j) y c).1,
        ∃ l,(v (k j) y c).2 i∈B j l := by
      rw [ae_all_iff]
      intro c
      rw [ae_all_iff]
      intro j
      exact ae_stateView_marks_covered_of_restriction ν (fun y ↦ v (k j) y c) (fun y ↦ Z y c)
        (hA j) (fun y ↦ hTarget (k j) y c)
        (hTargetNull c _ (measurableSet_ball.diff (hA j)) (hNull j))
    have hProj : Measurable (fun a : (Y×ℝ)×(∀ n,Ω n) ↦ a.1.1) := measurable_fst.comp measurable_fst
    exact ae_of_ae_map hProj.aemeasurable (hPt.symm ▸ hTarLaw)
  filter_upwards [hEq,hSrc,hTar] with a ha hS hT c
  apply tendsto_vague_of_matchesWithin_expandingStateRestrictions
    (fun n ↦ X n (a.2 n) c) (Z a.1.1 c) (fun n ↦ p n (a.2 n) c)
    (fun n ↦ v (k (d n)) a.1.1 c) (k∘d)
    ((tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id).comp hd)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)).comp hd)
    (fun n ↦ hSource n (k (d n)) (a.2 n) c) (fun n ↦ hTarget (k (d n)) a.1.1 c)
  filter_upwards [ha] with n he
  have hCountEq : borelWindowCountVector (B (d n)) (configuration (p n (a.2 n) c))=
      borelWindowCountVector (B (d n)) (configuration (v (k (d n)) a.1.1 c)) := by
    rw [hRead (d n) (hSource n (k (d n)) (a.2 n) c)]
    exact congrFun he c
  exact matchesWithin_of_equal_borelWindowCountVectors _ _ (hB (d n)) (pairwise_disjoint_diskGridCell _ _)
    (hS n c) (hT c (d n)) hCountEq
    (fun _ _ _ hu hv ↦ (norm_sub_le_of_mem_diskGridCell hu hv).trans (hMesh (d n)))

end NHBandPoisson
