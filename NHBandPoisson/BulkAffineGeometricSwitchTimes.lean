module

public import NHBandPoisson.BandSegmentRadialPrefix
public import NHBandPoisson.PoissonAffineWitnessGrid
public import NHBandPoisson.FiniteSegmentSwitchMarks
public import NHBandPoisson.NearestTieTimesPositiveScale

/-! Along any prescribed affine segment in the unfolded plane, the
actual matrix switch times match the Poisson switch times on the
original periodic and open-cut coupling. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandAffineSegmentTieTimes {W L : ℕ} (s : ℝ) (z a u : ℂ) (r : ℝ) (A : BandMatrix W L) : Set ℝ :=
  affineNearestTieTimes (bandSegmentUnfoldedPoints s z A) a u ∩ Ioo 0 r

theorem exists_bandAffineRadialPrefixEmbedding {W L : ℕ} (s : ℝ) (z a u : ℂ) (hu : ‖u‖ = 1)
    (r : ℝ) (A : BandMatrix W L) (m : ℕ) (hm : 0 < m) (hd : m < Fintype.card (Site W L))
    (hFar : ‖rankedUnfoldedBandSpectrum s z A 0‖+2*(‖a‖+r) < ‖rankedUnfoldedBandSpectrum s z A m‖) :
    ∃ f : Fin m ↪ Fin (Fintype.card (Site W L)),
      (∀ i, bandSegmentUnfoldedPoints s z A (f i) = rankedUnfoldedBandSpectrum s z A i.val) ∧
      ∀ j ∉ range f, ∀ t ∈ Icc 0 r,
        dist (u⁻¹*(bandSegmentUnfoldedPoints s z A (f ⟨0,hm⟩)-a)) (t:ℂ) <
          dist (u⁻¹*(bandSegmentUnfoldedPoints s z A j-a)) (t:ℂ) := by
  obtain ⟨f,hF,hLower⟩ := exists_bandRadialPrefixEmbedding s z A m hd
  refine ⟨f,congrFun hF,fun j hj t ht ↦ ?_⟩
  have hFirst : bandSegmentUnfoldedPoints s z A (f ⟨0,hm⟩) = rankedUnfoldedBandSpectrum s z A 0 :=
    congrFun hF ⟨0,hm⟩
  rw [dist_normalizedAffineCoordinates _ _ _ hu,dist_normalizedAffineCoordinates _ _ _ hu,hFirst]
  exact dist_lt_of_norm_gap_of_norm_le (norm_affineSegmentPoint_le a u hu ht) (hFar.trans_le (hLower j hj))

theorem bandAffineSegment_radialPrefix {W L : ℕ} (s : ℝ) (z a u : ℂ) (hu : ‖u‖ = 1)
    (r : ℝ) (A : BandMatrix W L) (m : ℕ) (hm : 0 < m) (hd : m < Fintype.card (Site W L))
    (hFar : ‖rankedUnfoldedBandSpectrum s z A 0‖+2*(‖a‖+r) < ‖rankedUnfoldedBandSpectrum s z A m‖) :
    bandAffineSegmentTieTimes s z a u r A =
      nearestTieTimes (fun i : Fin m ↦ u⁻¹*(rankedUnfoldedBandSpectrum s z A i.val-a)) ∩ Ioo 0 r := by
  obtain ⟨f,hF,hOut⟩ := exists_bandAffineRadialPrefixEmbedding s z a u hu r A m hm hd hFar
  let X := bandSegmentUnfoldedPoints s z A
  let Y (j : Fin (Fintype.card (Site W L))) := u⁻¹*(X j-a)
  have hAll : Y ∘ f = (fun i : Fin m ↦ u⁻¹*(rankedUnfoldedBandSpectrum s z A i.val-a)) := by
    funext i
    exact congrArg (fun x ↦ u⁻¹*(x-a)) (hF i)
  change affineNearestTieTimes X a u ∩ Ioo 0 r = _
  rw [affineNearestTieTimes_eq_normalized X a u hu]
  change nearestTieTimes Y ∩ Ioo 0 r = _
  rw [nearestTieTimes_inter_Ioo_eq_of_far_outside Y f ⟨0,hm⟩ r hOut,hAll]

def affineDirectedSegmentSwitchMarks {I : Type*} (x : I → ℂ) (a u : ℂ)
    (r : ℝ) : Set SegmentSwitchMark :=
  directedSegmentSwitchMarks (fun i ↦ u⁻¹*(x i-a)) x r

theorem bandAffineDirectedSegmentSwitchMarks_radialPrefix {W L : ℕ} (s : ℝ) (z a u : ℂ) (hu : ‖u‖ = 1)
    (r : ℝ) (A : BandMatrix W L) (m : ℕ) (hm : 0 < m) (hd : m < Fintype.card (Site W L))
    (hFar : ‖rankedUnfoldedBandSpectrum s z A 0‖+2*(‖a‖+r) < ‖rankedUnfoldedBandSpectrum s z A m‖) :
    affineDirectedSegmentSwitchMarks (bandSegmentUnfoldedPoints s z A) a u r =
      affineDirectedSegmentSwitchMarks (fun i : Fin m ↦ rankedUnfoldedBandSpectrum s z A i.val) a u r := by
  obtain ⟨f,hF,hOut⟩ := exists_bandAffineRadialPrefixEmbedding s z a u hu r A m hm hd hFar
  let X := bandSegmentUnfoldedPoints s z A
  let Y (j : Fin (Fintype.card (Site W L))) := u⁻¹*(X j-a)
  change directedSegmentSwitchMarks Y X r = _
  rw [directedSegmentSwitchMarks_eq_of_far_outside Y X f ⟨0,hm⟩ r hOut]
  unfold affineDirectedSegmentSwitchMarks
  congr 1
  · exact funext fun i ↦ congrArg (fun x ↦ u⁻¹*(x-a)) (hF i)
  · exact funext hF

theorem nearestTieTimes_inter_Ioo_eq_image_rescale {I : Type*} (x : I → ℂ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    nearestTieTimes x ∩ Ioo 0 b =
      (fun t : ℝ ↦ (b/r)*t) '' (nearestTieTimes (fun i ↦ ((r/b:ℝ):ℂ)*x i) ∩ Ioo 0 r) := by
  have he := nearestTieTimes_positiveScale_inter_Ioo x (div_pos hr hb) b
  rw [div_mul_cancel₀ r hb.ne'] at he
  rw [he,image_image]
  have hId : (fun t : ℝ ↦ (b/r)*((r/b)*t)) = id := by
    funext t
    change (b/r)*(r/b*t) = t
    field_simp [hr.ne',hb.ne']
  rw [hId,image_id]

set_option maxHeartbeats 26000000 in
theorem ae_bandMovingAffineMarkedSwitches_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    (aₙ uₙ : ℕ → ℂ) (rₙ : ℕ → ℝ) (huₙ : ∀ n, ‖uₙ n‖ = 1) (hrₙ : ∀ n, 0 < rₙ n)
    (a u : ℂ) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    (hA : Tendsto aₙ atTop (𝓝 a)) (hU : Tendsto uₙ atTop (𝓝 u)) (hR : Tendsto rₙ atTop (𝓝 r)) :
    ∀ᵐ p ∂P, ∃ E : Set ℕ, E.Finite ∧
      ∃ T : E → SegmentSwitchMark, ∃ F : ℕ → Bool → E → SegmentSwitchMark,
        affineNearestTieTimes (radialSpectralPoint p.1.1) a u ∩ Ioo 0 r = range (Prod.fst ∘ T) ∧
        affineDirectedSegmentSwitchMarks (radialSpectralPoint p.1.1) a u r = range T ∧ Injective (Prod.fst ∘ T) ∧
        (∀ v, Tendsto (fun n ↦ F n v) atTop (𝓝 T)) ∧
        ∀ᶠ n in atTop, ∀ v : Bool, Injective (Prod.fst ∘ F n v) ∧
          bandAffineSegmentTieTimes (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (cutPairView (p.2 n) v) =
            range (Prod.fst ∘ F n v) ∧
          affineDirectedSegmentSwitchMarks (bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v))
            (aₙ n) (uₙ n) (rₙ n) = range (F n v) := by
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  filter_upwards [hAS,hτ.quasiMeasurePreserving.ae (ae_exists_affinePrefix_witnessGrid_with_normGap a u hu hr)]
    with p hp ⟨m,hm,hTail,k,w,hWin,hWit⟩
  let X := radialSpectralPoint (τ p)
  let U (j : ℕ) := u⁻¹*(X j-a)
  let Y (i : Fin m) := U i.val
  let t := dyadicRealSegmentCenter r k
  have ht : StrictMono t := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)) hr
  have ht₀ : t 0 = 0 := by simp [t,dyadicRealSegmentCenter]
  have htEnd : t (2^k) = r := by
    unfold t dyadicRealSegmentCenter
    rw [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity),one_mul]
  let E := witnessGridChangeEdges (2^k) w
  let Xₘ (i : Fin m) := X i.val
  let T (j : E) := witnessGridMark Y Xₘ w j.val
  let R (n : ℕ) (v : Bool) (j : ℕ) := rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v) j
  let G (n : ℕ) (v : Bool) (i : Fin m) := (uₙ n)⁻¹*(R n v i.val-aₙ n)
  let Yₙ (n : ℕ) (v : Bool) (i : Fin m) := ((r/rₙ n:ℝ):ℂ)*G n v i
  let Rₘ (n : ℕ) (v : Bool) (i : Fin m) := R n v i.val
  let F₀ (n : ℕ) (v : Bool) (j : E) := witnessGridMark (Yₙ n v) (Rₘ n v) w j.val
  let F (n : ℕ) (v : Bool) (j : E) : SegmentSwitchMark := ((rₙ n/r)*(F₀ n v j).1,(F₀ n v j).2)
  have hFar (t : ℝ) (ht : t ∈ Icc 0 r) (j : ℕ) (hj : m ≤ j) :
      dist (U 0) (t:ℂ) < dist (U j) (t:ℂ) := by
    change dist (u⁻¹*(X 0-a)) (t:ℂ) < dist (u⁻¹*(X j-a)) (t:ℂ)
    rw [dist_normalizedAffineCoordinates _ _ _ hu,dist_normalizedAffineCoordinates _ _ _ hu]
    exact dist_lt_of_norm_gap_of_norm_le (norm_affineSegmentPoint_le a u hu ht) (hTail j hj)
  have hP := witnessGridTime_represents_nearestTieTimes Y t ht (2^k) r ht₀ htEnd w hWin hWit
  have hT : affineNearestTieTimes X a u ∩ Ioo 0 r = range (Prod.fst ∘ T) := by
    rw [affineNearestTieTimes_eq_normalized _ _ _ hu]
    exact (nearestTieTimes_inter_Ioo_eq_radialPrefix U m hm r hFar).trans hP.1
  have hMarked := witnessGridMark_represents_directedSegmentSwitchMarks Y Xₘ t ht
    (2^k) r ht₀ htEnd w hWin hWit
  have hMarks : affineDirectedSegmentSwitchMarks X a u r = range T := by
    change directedSegmentSwitchMarks U X r = _
    have hF (i : ℕ) (hi : i ∉ range (Fin.val : Fin m → ℕ)) : ∀ t ∈ Icc 0 r,
        dist (U 0) (t:ℂ) < dist (U i) (t:ℂ) := by
      have hmᵢ : m ≤ i := le_of_not_gt (fun h ↦ hi ⟨⟨i,h⟩,rfl⟩)
      exact fun t ht ↦ hFar t ht i hmᵢ
    rw [directedSegmentSwitchMarks_eq_of_far_outside U X Fin.val ⟨0,hm⟩ r hF]
    exact hMarked.1
  have hRnk (v : Bool) (j : ℕ) : Tendsto (fun n ↦ R n v j) atTop (𝓝 (X j)) := tendsto_pi_nhds.mp (hp v) j
  have hu₀ : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hScale : Tendsto (fun n ↦ r/rₙ n) atTop (𝓝 1) := by
    change Tendsto ((fun _ : ℕ ↦ r)/rₙ) atTop (𝓝 1)
    simpa only [div_self hr.ne'] using (tendsto_const_nhds (x := r)).div hR hr.ne'
  have hScaleC : Tendsto (fun n ↦ ((r/rₙ n:ℝ):ℂ)) atTop (𝓝 1) := by
    change Tendsto (Complex.ofReal ∘ (fun n ↦ r/rₙ n)) atTop (𝓝 1)
    have h := (Complex.continuous_ofReal.tendsto (1:ℝ)).comp hScale
    simpa only [Complex.ofReal_one] using h
  have hReturn : Tendsto (fun n ↦ rₙ n/r) atTop (𝓝 1) := by simpa only [div_self hr.ne'] using hR.div_const r
  have hOne (v : Bool) : Tendsto (fun n ↦ F₀ n v) atTop (𝓝 T) ∧
      ∀ᶠ n in atTop,
        directedSegmentSwitchMarks (Yₙ n v) (Rₘ n v) r = range (F₀ n v) ∧
        Injective (Prod.fst ∘ F₀ n v) ∧
        nearestTieTimes (Yₙ n v) ∩ Ioo 0 r = range (Prod.fst ∘ F₀ n v) := by
    have hNear : Tendsto (fun n ↦ Yₙ n v) atTop (𝓝 Y) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have H := hScaleC.mul ((hU.inv₀ hu₀).mul ((hRnk v i.val).sub hA))
      simpa only [one_mul] using H
    have hRawNear : Tendsto (fun n ↦ Rₘ n v) atTop (𝓝 Xₘ) :=
      tendsto_pi_nhds.mpr fun i ↦ hRnk v i.val
    have hM := witnessGridMark_tendsto_and_represents_directedSegmentSwitchMarks hNear hRawNear
      t ht (2^k) r ht₀ htEnd w hWin hWit
    have hT := witnessGridTime_tendsto_and_represents_nearestTieTimes hNear t ht (2^k) r ht₀ htEnd w hWin hWit
    refine ⟨hM.1,?_⟩
    filter_upwards [hM.2,hT.2] with n hM hT
    exact ⟨hM.1,hM.2,hT.1⟩
  refine ⟨E,finite_witnessGridChangeEdges _ _,T,F,hT,hMarks,hP.2,fun v ↦ ?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    have h := tendsto_pi_nhds.mp (hOne v).1 j
    have hTime : Tendsto (fun n ↦ (F n v j).1) atTop (𝓝 (T j).1) := by
      simpa only [one_mul] using hReturn.mul h.fst_nhds
    exact hTime.prodMk_nhds h.snd_nhds
  have hDim : ∀ᶠ n in atTop, m < Fintype.card (Site (W n) (L n)) := by
    have h := hN.eventually (eventually_gt_atTop m)
    simpa only [card_site] using h
  apply eventually_all.mpr
  intro v
  have hGap : ∀ᶠ n in atTop, ‖R n v 0‖+2*(‖aₙ n‖+rₙ n) < ‖R n v m‖ :=
    (((hRnk v 0).norm).add ((hA.norm.add hR).const_mul 2)).eventually_lt (hRnk v m).norm (hTail m le_rfl)
  filter_upwards [hDim,hGap,(hOne v).2] with n hn hGap hOne
  refine ⟨fun i j he ↦ hOne.2.1 (mul_left_cancel₀ (div_ne_zero (hrₙ n).ne' hr.ne') he),?_,?_⟩
  · have hPrefix := bandAffineSegment_radialPrefix (s n) (z n) (aₙ n) (uₙ n) (huₙ n) (rₙ n)
      (cutPairView (p.2 n) v) m hm hn hGap
    have hBack := nearestTieTimes_inter_Ioo_eq_image_rescale (G n v) hr (hrₙ n)
    change nearestTieTimes (G n v) ∩ Ioo 0 (rₙ n) =
        (fun t : ℝ ↦ (rₙ n/r)*t) '' (nearestTieTimes (Yₙ n v) ∩ Ioo 0 r) at hBack
    rw [hPrefix,hBack,hOne.2.2,← range_comp]
    rfl
  · have hPrefix := bandAffineDirectedSegmentSwitchMarks_radialPrefix (s n) (z n) (aₙ n) (uₙ n)
      (huₙ n) (rₙ n) (cutPairView (p.2 n) v) m hm hn hGap
    have hBack := directedSegmentSwitchMarks_eq_image_rescale (G n v) (Rₘ n v) hr (hrₙ n)
    change directedSegmentSwitchMarks (G n v) (Rₘ n v) (rₙ n) =
        (fun p : SegmentSwitchMark ↦ ((rₙ n/r)*p.1,p.2)) '' directedSegmentSwitchMarks (Yₙ n v) (Rₘ n v) r at hBack
    rw [hPrefix]
    change directedSegmentSwitchMarks (G n v) (Rₘ n v) (rₙ n) = _
    rw [hBack,hOne.1,← range_comp]
    rfl

theorem ae_bandMovingAffineGeometricSwitchTime_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    (aₙ uₙ : ℕ → ℂ) (rₙ : ℕ → ℝ) (huₙ : ∀ n, ‖uₙ n‖ = 1) (hrₙ : ∀ n, 0 < rₙ n)
    (a u : ℂ) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    (hA : Tendsto aₙ atTop (𝓝 a)) (hU : Tendsto uₙ atTop (𝓝 u)) (hR : Tendsto rₙ atTop (𝓝 r)) :
    ∀ᵐ p ∂P, ∃ E : Set ℕ, E.Finite ∧
      ∃ T : E → ℝ, ∃ F : ℕ → Bool → E → ℝ,
        affineNearestTieTimes (radialSpectralPoint p.1.1) a u ∩ Ioo 0 r = range T ∧ Injective T ∧
        (∀ v, Tendsto (fun n ↦ F n v) atTop (𝓝 T)) ∧
        ∀ᶠ n in atTop, ∀ v : Bool, Injective (F n v) ∧
          bandAffineSegmentTieTimes (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (cutPairView (p.2 n) v) =
            range (F n v) := by
  filter_upwards [ae_bandMovingAffineMarkedSwitches_on_orderedCoupling W L s z hN P hTarget hAS
    aₙ uₙ rₙ huₙ hrₙ a u hu hr hA hU hR] with p ⟨E,hE,T,F,hT,_,hInj,hNear,hEventually⟩
  refine ⟨E,hE,Prod.fst ∘ T,fun n v ↦ Prod.fst ∘ F n v,hT,hInj,fun v ↦ ?_,?_⟩
  · exact tendsto_pi_nhds.mpr fun j ↦ (tendsto_pi_nhds.mp (hNear v) j).fst_nhds
  · exact hEventually.mono fun n hn v ↦ ⟨(hn v).1,(hn v).2.1⟩

theorem ae_bandAffineGeometricSwitchTime_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    (a u : ℂ) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂P, ∃ E : Set ℕ, E.Finite ∧
      ∃ T : E → ℝ, ∃ F : ℕ → Bool → E → ℝ,
        affineNearestTieTimes (radialSpectralPoint p.1.1) a u ∩ Ioo 0 r = range T ∧ Injective T ∧
        (∀ v, Tendsto (fun n ↦ F n v) atTop (𝓝 T)) ∧
        ∀ᶠ n in atTop, ∀ v : Bool, Injective (F n v) ∧
          bandAffineSegmentTieTimes (s n) (z n) a u r (cutPairView (p.2 n) v) = range (F n v) :=
  ae_bandMovingAffineGeometricSwitchTime_on_orderedCoupling W L s z hN P hTarget hAS
    (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ r) (fun _ ↦ hu) (fun _ ↦ hr)
    a u hu hr tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

end NHBandPoisson
