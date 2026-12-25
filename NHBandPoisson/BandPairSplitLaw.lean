module

public import NHBandPoisson.BandPairChartSplit
public import NHBandPoisson.ProductGaussianSlices

/-! The pivot and free coordinates of the ordinary band matrix are
independent entries, under both the Gaussian and volume laws. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

abbrev BandPairSplitIndex (q : BandPairPivots G W) :=
  (Site W ℓ ⊕ Site W ℓ) ⊕ (Σ r : Site W ℓ, BandPairFreeLabel q r)

def bandPairSplitIndexEquiv (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) :
    BandPairSplitIndex q ≃ (Σ r : Site W ℓ, BandPairActive G r) where
  toFun
    | .inl (.inl r) => ⟨r,bandPairDiagonalLabel G r⟩
    | .inl (.inr r) => ⟨r,q r⟩
    | .inr ⟨r,j⟩ => ⟨r,j.val⟩
  invFun p :=
    if hp : p.2≠bandPairDiagonalLabel G p.1 then
      if hj : p.2≠q p.1 then .inr ⟨p.1,⟨p.2,hp,hj⟩⟩ else .inl (.inr p.1)
    else .inl (.inl p.1)
  left_inv p := by
    rcases p with (r|r)|⟨r,j⟩
    · simp only [ne_eq,not_true_eq_false,dite_false]
    · simp [hq r]
    · simp only [dite_eq_left j.property.1,dite_eq_left j.property.2]
  right_inv p := by
    rcases p with ⟨r,j⟩
    by_cases hd : j=bandPairDiagonalLabel G r
    · subst j
      simp only [ne_eq,not_true_eq_false,dite_false]
    by_cases hk : j=q r
    · subst j
      simp only [dite_eq_left (hq r),ne_eq,not_true_eq_false,dite_false]
    · simp only [dite_eq_left hd,dite_eq_left hk]

noncomputable def bandPairSplitCoordinatesLaw (q : BandPairPivots G W) (μ : Measure ℂ) :
    Measure (BandPairChartCoordinates q) :=
  ((Measure.pi fun _ : Site W ℓ ↦ μ).prod (Measure.pi fun _ : Site W ℓ ↦ μ)).prod
    (Measure.pi fun r : Site W ℓ ↦ Measure.pi fun _ : BandPairFreeLabel q r ↦ μ)

set_option maxHeartbeats 1800000 in
theorem measurePreserving_bandPairSplitRows (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) (μ : Measure ℂ) [SigmaFinite μ] :
    MeasurePreserving (bandPairSplitRows q)
      (Measure.pi fun r : Site W ℓ ↦ Measure.pi fun _ : BandPairActive G r ↦ μ)
      (bandPairSplitCoordinatesLaw q μ) := by
  let I := BandPairSplitIndex q
  let T := Site W ℓ ⊕ Site W ℓ
  let U := Σ r : Site W ℓ, BandPairFreeLabel q r
  let c := MeasurableEquiv.piCurry (fun (_ : Site W ℓ) (_ : _) ↦ ℂ :
    ∀ r : Site W ℓ, BandPairActive G r → Type)
  let E := bandPairSplitIndexEquiv q hq
  let e := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) E.symm
  let t := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ↦ ℂ)
  let u := MeasurableEquiv.sumPiEquivProdPi (fun _ : T ↦ ℂ)
  let v := MeasurableEquiv.piCurry (fun (_ : Site W ℓ) (_ : _) ↦ ℂ :
    ∀ r : Site W ℓ, BandPairFreeLabel q r → Type)
  have hc := (measurePreserving_piCurry (fun (r : Site W ℓ) (_ : BandPairActive G r) ↦ μ)).symm
  have he := measurePreserving_piCongrLeft (fun _ : I ↦ μ) E.symm
  have ht := measurePreserving_sumPiEquivProdPi (fun _ : I ↦ μ)
  have hu := measurePreserving_sumPiEquivProdPi (fun _ : T ↦ μ)
  have hv := measurePreserving_piCurry (fun (r : Site W ℓ) (_ : BandPairFreeLabel q r) ↦ μ)
  have hMap := (hu.prod hv).comp (ht.comp (he.comp hc))
  have hFun : bandPairSplitRows q = (Prod.map u v) ∘ t ∘ e ∘ c.symm := by
    funext y
    apply Prod.ext
    · apply Prod.ext
      · funext r
        change y r (bandPairDiagonalLabel G r) = e (c.symm y) (.inl (.inl r))
        rw [piCongrLeft_complex_apply E]
        rfl
      · funext r
        change y r (q r) = e (c.symm y) (.inl (.inr r))
        rw [piCongrLeft_complex_apply E]
        rfl
    · funext r j
      change y r j.val = e (c.symm y) (.inr ⟨r,j⟩)
      rw [piCongrLeft_complex_apply E]
      rfl
  rw [hFun]
  exact hMap

theorem bandPairMatrixLaw_eq_map_joinPairRows (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) :
    bandPairMatrixLaw G W=(bandPairSplitCoordinatesLaw q (entryLaw W)).map
      (fun p ↦ assembleBandPairRows G (bandPairJoinRows q p)) := by
  let E := bandPairSplitRowsEquiv q hq
  let T := fun p : BandPairChartCoordinates q ↦ assembleBandPairRows G (bandPairJoinRows q p)
  have hJoin : bandPairJoinRows q = E.symm := by
    funext p
    apply E.injective
    change (bandPairSplitRows q (bandPairJoinRows q p))=E (E.symm p)
    rw [bandPairSplitRows_joinRows q hq,ContinuousLinearEquiv.apply_symm_apply]
  have hT : Measurable T := by
    unfold T
    rw [hJoin]
    exact (continuous_assembleBandPairRows G).measurable.comp E.symm.continuous.measurable
  have hMP := measurePreserving_bandPairSplitRows q hq (entryLaw W)
  rw [← hMP.map_eq,Measure.map_map hT hMP.measurable,bandPairMatrixLaw_eq_map_rows]
  congr 1
  funext y
  exact (congrArg (assembleBandPairRows G) (bandPairJoinRows_splitRows q y)).symm

end NHBandPoisson
