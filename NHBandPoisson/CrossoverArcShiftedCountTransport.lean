module

public import NHBandPoisson.CrossoverConditionalPoissonTransport
public import NHBandPoisson.CrossoverArcCountVectorMoments

/-! Apply the conditional transport bound to disk-shifted arc pencils. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W L : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- The total observed counts after independent uniform disk shifts of
the arcs of one sample from the band ensemble. -/
def crossoverArcShiftedCountLaw (A : J → Finset (Fin L)) (a : J → Fin L → ℂ)
    (ε : ℂ) (m : ℝ) (D : I → Set ℂ) : Measure (I → ℕ) :=
  ((matrixLaw W L).prod (Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift m))).map
    (fun p ↦ sumCountVectors (fun j i ↦ crossoverArcShiftedWindowCount (A j) (a j) ε (D i) (p.1,p.2 j)))

theorem crossoverArcShiftedCountLaw_eq_bind
    (A : J → Finset (Fin L)) (a : J → Fin L → ℂ) (ε : ℂ)
    {m : ℝ} (hm : 0<m) {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) :
    crossoverArcShiftedCountLaw (W:=W) A a ε m D =
      (matrixLaw W L).bind (fun X ↦
        (Measure.pi (fun j ↦ crossoverArcShiftedCountKernel (A j) (a j) ε m hD X)).map sumCountVectors) := by
  let ξ := Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift m)
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift m) := isProbabilityMeasure_crossoverArcUniformDiskShift hm
  have : IsProbabilityMeasure ξ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let F (p : BandMatrix W L × (J → ℂ)) (j : J) (i : I) :=
    crossoverArcShiftedWindowCount (A j) (a j) ε (D i) (p.1,p.2 j)
  have hF : Measurable F := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (measurable_crossoverArcShiftedWindowCount _ _ _ (hD i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hSum : Measurable (sumCountVectors (I:=I) (J:=J)) := Measurable.of_discrete
  change ((matrixLaw W L).prod ξ).map (sumCountVectors ∘ F)=_
  rw [Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable (hSum.comp hF).aemeasurable]
  apply Measure.bind_congr_right
  exact ae_of_all _ fun X ↦ by
    change (ξ.map (Prod.mk X)).map (sumCountVectors ∘ F)=_
    rw [Measure.map_map (hSum.comp hF) measurable_prodMk_left]
    change ξ.map (sumCountVectors ∘ (fun t ↦ F (X,t)))=_
    have hFX : Measurable (fun t : J → ℂ ↦ F (X,t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [← Measure.map_map hSum hFX]
    exact congrArg (Measure.map sumCountVectors)
      (map_crossoverArcShiftedCountVectors_independent_diskShifts A X a ε hm hD)

/-- The coupling cost of the actual shifted pencils, expressed using
their conditional intensities and the number of discarded roots. -/
theorem exists_crossoverArcShiftedPoissonTransport (hW : 0<W)
    (A : J → Finset (Fin L)) (a : J → Fin L → ℂ) {ε : ℂ} (hε : ε≠0)
    {m : ℝ} (hm : 0<m) (d : J → ℝ) (hd : ∀ j,0<d j)
    {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (ν : I → ℝ≥0) :
    let U := ⋃ i,D i
    let f j (X : BandMatrix W L) u := crossoverRingArcDiskShiftIntensity (A j) (a j) ε m (d j) (X,u)
    let N j (X : BandMatrix W L) t := crossoverArcShiftedWindowCount (A j) (a j) ε U (X,t)
    ∃ Γ : Measure ((I → ℕ) × (I → ℕ)),
      Γ.map Prod.fst=crossoverArcShiftedCountLaw (W:=W) A a ε m D ∧
      Γ.map Prod.snd=poissonCountVectorLaw ν ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤
        (∫⁻ X,ENNReal.ofReal (∑ j,(∫ u in U,f j X u)^2) ∂matrixLaw W L)+
        2*(∫⁻ X,∫⁻ t : J → ℂ,∑ j,ENNReal.ofReal (multipleHitCount (N j X (t j):ℝ))
            ∂Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift m) ∂matrixLaw W L)+
        (∫⁻ X,ENNReal.ofReal (∑ i,|(∑ j,∫ u in D i,f j X u)-(ν i:ℝ)|) ∂matrixLaw W L) := by
  intro U f N
  let σ := matrixLaw W L
  let ξ := crossoverArcUniformDiskShift m
  let κ j := crossoverArcShiftedCountKernel (W:=W) (A j) (a j) ε m hD
  have : ∀ j,IsMarkovKernel (κ j) := fun j ↦ isMarkovKernel_crossoverArcShiftedCountKernel _ _ _ hm hD
  have : IsProbabilityMeasure ξ := isProbabilityMeasure_crossoverArcUniformDiskShift hm
  have hSep : ∀ᵐ X ∂σ,∀ j,(crossoverRingArcPencilPolynomial (A j) X (a j) ε).Separable := by
    rw [ae_all_iff]
    exact fun j ↦ ae_crossoverRingArcPencilPolynomial_separable hW _ _ hε
  have hI : ∀ᵐ X ∂σ,∀ j i,Integrable (fun k : I → ℕ ↦ (k i:ℝ)) (κ j X) := by
    filter_upwards [hSep] with X hX
    exact fun j i ↦ integrable_crossoverArcShiftedCountKernel_coord _ _ _ hε (hX j).ne_zero hm hD i
  have hM : ∀ᵐ X ∂σ,∀ j i,countVectorCoordinateMean (κ j X) i=∫ u in D i,f j X u := by
    rw [ae_all_iff]
    exact fun j ↦ ae_crossoverArcShiftedCountKernel_coordinateMean hW _ _ hε hm (hd j) hD
  have hU : IsCompact U := isCompact_iUnion hD
  have hCell (j : J) (X : BandMatrix W L) (i : I) : IntegrableOn (f j X) (D i) volume := by
    have : IsFiniteMeasure ((volume : Measure ℂ).restrict (D i)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact (hD i).measure_lt_top⟩
    let K : ℝ := (W*(A j).card:ℕ)/(Real.pi*m^2)
    have hF : Measurable (f j X) := (measurable_crossoverRingArcDiskShiftIntensity _ _ _ _ _).comp
      (measurable_const.prodMk measurable_id)
    exact (integrable_const K).mono' hF.aestronglyMeasurable (ae_of_all _ fun u ↦ by
      have h := crossoverRingArcDiskShiftIntensity_bounds (A j) (a j) ε hm (hd j) (X,u)
      exact (Real.norm_of_nonneg h.1).trans_le h.2)
  have hUnion X j : (∑ i,∫ u in D i,f j X u)=∫ u in U,f j X u :=
    (integral_iUnion_fintype (fun i ↦ (hD i).measurableSet) hDis (hCell j X)).symm
  obtain ⟨Γ,hΓ₁,hΓ₂,hCost⟩ := exists_crossoverConditionalPoissonTransport σ κ ν hI
  refine ⟨Γ, hΓ₁.trans (crossoverArcShiftedCountLaw_eq_bind A a ε hm hD).symm,hΓ₂,hCost.trans_eq ?_⟩
  have hSquare :
      (∫⁻ X,ENNReal.ofReal (∑ j,(∑ i,countVectorCoordinateMean (κ j X) i)^2) ∂σ) =
        ∫⁻ X,ENNReal.ofReal (∑ j,(∫ u in U,f j X u)^2) ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [hM] with X hX
    simp only [hX,hUnion]
  have hRates :
      (∫⁻ X,ENNReal.ofReal (∑ i,|(∑ j,countVectorCoordinateMean (κ j X) i)-(ν i:ℝ)|) ∂σ) =
        ∫⁻ X,ENNReal.ofReal (∑ i,|(∑ j,∫ u in D i,f j X u)-(ν i:ℝ)|) ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [hM] with X hX
    simp only [hX]
  have hDiscard :
      (∫⁻ X,ENNReal.ofReal (∑ j,expectedCountVectorMultipleHit (κ j X)) ∂σ) =
        ∫⁻ X,∫⁻ t : J → ℂ,∑ j,ENNReal.ofReal (multipleHitCount (N j X (t j):ℝ))
          ∂Measure.pi (fun _ : J ↦ ξ) ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [hSep] with X hX
    have hNN (y : ℝ) : 0≤multipleHitCount y := by
      unfold multipleHitCount
      split_ifs with hy
      · linarith
      · exact le_rfl
    have hJ (j : J) : Measurable (fun t ↦ ENNReal.ofReal (multipleHitCount (N j X t:ℝ))) :=
      (measurable_multipleHitCount.comp
        ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
          ((measurable_crossoverArcShiftedWindowCount _ _ _ hU).comp
            (measurable_const.prodMk measurable_id)))).ennreal_ofReal
    have hEM (j : J) : 0≤expectedCountVectorMultipleHit (κ j X) :=
      integral_nonneg (fun k ↦ hNN (countVectorTotal k))
    have hEval j : Measurable (fun t : J → ℂ ↦ ENNReal.ofReal (multipleHitCount (N j X (t j):ℝ))) :=
      (hJ j).comp (measurable_pi_apply j)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hEM j),
      lintegral_finsetSum _ (fun j _ ↦ hEval j)]
    apply Finset.sum_congr rfl
    intro j _
    let F (t : ℂ) (i : I) := crossoverArcShiftedWindowCount (A j) (a j) ε (D i) (X,t)
    have hF : Measurable F := Measurable.of_eval fun i ↦
      (measurable_crossoverArcShiftedWindowCount _ _ _ (hD i)).comp (measurable_const.prodMk measurable_id)
    have hE : Measurable (fun k : I → ℕ ↦ multipleHitCount (countVectorTotal k:ℝ)) := Measurable.of_discrete
    change ENNReal.ofReal (∫ k,multipleHitCount (countVectorTotal k:ℝ) ∂ξ.map F)=_
    rw [integral_map hF.aemeasurable hE.aestronglyMeasurable]
    have hEq (t : ℂ) : countVectorTotal (F t)=N j X t :=
      (crossoverArcShiftedWindowCount_iUnion _ _ _ hε (hX j).ne_zero D hDis t).symm
    simp_rw [hEq]
    have hInt : Integrable (fun t ↦ multipleHitCount (N j X t:ℝ)) ξ := by
      let K := (crossoverRingArcPencilPolynomial (A j) X (a j) ε).roots.toFinset.card
      have hNm : Measurable (fun t ↦ N j X t) := (measurable_crossoverArcShiftedWindowCount _ _ _ hU).comp
        (measurable_const.prodMk measurable_id)
      refine (integrable_const (K:ℝ)).mono'
        (measurable_multipleHitCount.comp ((Measurable.of_discrete : Measurable (Nat.cast : ℕ→ℝ)).comp hNm)).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (hNN _)]
      have hN (t : ℂ) : (N j X t:ℝ)≤(K:ℝ) := by
        exact_mod_cast crossoverArcShiftedWindowCount_le_roots _ _ _ hε (hX j).ne_zero U t
      unfold multipleHitCount
      split_ifs
      · exact hN t
      · positivity
    rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun t ↦ hNN (N j X t))]
    have hm := lintegral_map (μ:=Measure.pi (fun _ : J ↦ ξ))
      (g:=fun t : J → ℂ ↦ t j) (hJ j) (measurable_pi_apply j)
    rw [(measurePreserving_eval (fun _ : J ↦ ξ) j).map_eq] at hm
    exact hm
  rw [hSquare,hDiscard,hRates]

end NHBandPoisson
