module

public import NHBandPoisson.BulkSegmentBadEvent
public import NHBandPoisson.FiniteSegmentSingleSwitch

/-! The finite matrix readout uses the actual unfolded spectrum
throughout the segment between the two endpoint centers. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set

namespace NHBandPoisson

def bandSingleNearestSwitch {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v : Bool) (A : BandMatrix W L) : Prop :=
  finiteSegmentSingleSwitch (fun i ↦ (s : ℂ)*(orderedEigenvalues (cutPairView A v) i-z)) r
    (bandNearestPairAtUnfoldedSeparation s z r v A)

set_option maxHeartbeats 9500000 in
theorem bandSingleNearestSwitch_of_not_bad {W L : ℕ} {s : ℝ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hCard : 2 < Fintype.card (Site W L)) {v : Bool} {A : BandMatrix W L}
    (hE : A ∈ bandDistinctNearestPairEvent s z r v)
    (hGood : A ∉ bandSegmentBadEvent s z r) :
    bandSingleNearestSwitch s z r v A := by
  let B := cutPairView A v
  let f (i : Fin (Fintype.card (Site W L))) := (s : ℂ)*(orderedEigenvalues B i-z)
  let g (i : Fin (Fintype.card (Site W L))) := (s : ℂ)*(orderedEigenvalues B i-(z+(r : ℂ)/(s : ℂ)))
  have hFar : ‖bandSegmentRadialRank s z r v false 0 A‖+2*r < ‖bandSegmentRadialRank s z r v false 2 A‖ :=
    lt_of_not_ge fun h ↦ hGood ⟨v,Or.inl h⟩
  have hStrict (b : Bool) : ‖bandSegmentRadialRank s z r v b 0 A‖ < ‖bandSegmentRadialRank s z r v b 1 A‖ :=
    lt_of_not_ge fun h ↦ hGood ⟨v,Or.inr ⟨b,h⟩⟩
  have hs : s ≠ 0 := by
    intro h
    have hZ (k : ℕ) : bandSegmentRadialRank s z r v false k A = 0 := by
      simp only [bandSegmentRadialRank, rankedUnfoldedBandSpectrum, h, Complex.ofReal_zero, zero_mul,
        norm_zero, finiteRankedReadout]
      cases finiteRankedLabel (fun _ : Fin (Fintype.card (Site W L)) ↦ (0 : ℝ)) k <;> rfl
    rw [hZ, hZ, norm_zero] at hFar
    linarith
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hTrans (i : Fin (Fintype.card (Site W L))) : g i = f i - (r : ℂ) := by
    dsimp only [f, g]
    rw [sub_add_eq_sub_sub, mul_sub, mul_div_cancel₀ _ hsC]
  let S := fun i ↦ ‖f i‖
  let T := fun i ↦ dist (f i) (r : ℂ)
  have hT : (fun i ↦ ‖g i‖) = T := by
    funext i
    change ‖g i‖ = dist (f i) (r : ℂ)
    rw [hTrans, dist_eq_norm]
  have hCard' : 2 < Fintype.card (Fin (Fintype.card (Site W L))) := by simpa only [Fintype.card_fin] using hCard
  obtain ⟨i₀, hi₀⟩ := exists_finiteTieRank_eq S (k := 0) (by omega)
  obtain ⟨i₁, hi₁⟩ := exists_finiteTieRank_eq S (k := 1) (by omega)
  obtain ⟨i₂, hi₂⟩ := exists_finiteTieRank_eq S hCard'
  obtain ⟨j₀, hj₀⟩ := exists_finiteTieRank_eq T (k := 0) (by omega)
  obtain ⟨j₁, hj₁⟩ := exists_finiteTieRank_eq T (k := 1) (by omega)
  have hF {k : ℕ} {i : Fin (Fintype.card (Site W L))} (hi : finiteTieRank S i = k) :
      bandSegmentRadialRank s z r v false k A = f i := by
    simp only [bandSegmentRadialRank, Bool.false_eq_true, ite_false, zero_div, add_zero, rankedUnfoldedBandSpectrum]
    exact finiteRankedReadout_eq f 0 hi
  have hG {k : ℕ} {j : Fin (Fintype.card (Site W L))} (hj : finiteTieRank T j = k) :
      bandSegmentRadialRank s z r v true k A = g j := by
    simp only [bandSegmentRadialRank, ite_true, rankedUnfoldedBandSpectrum]
    exact finiteRankedReadout_eq g 0 (hT.symm ▸ hj)
  have hPair : bandNearestPairAtUnfoldedSeparation s z r v A = (f i₀,f j₀) := by
    calc
      _ = (bandSegmentRadialRank s z r v false 0 A, bandSegmentRadialRank s z r v true 0 A+(r : ℂ)) := by
        simp [bandNearestPairAtUnfoldedSeparation, bandSegmentRadialRank]
      _ = _ := by rw [hF hi₀, hG hj₀, hTrans, sub_add_cancel]
  have hNe : f i₀ ≠ f j₀ := by
    change (bandNearestPairAtUnfoldedSeparation s z r v A).1 ≠ (bandNearestPairAtUnfoldedSeparation s z r v A).2 at hE
    rw [hPair] at hE
    exact hE
  have h0 : ‖f i₀‖ < ‖f i₁‖ := by simpa only [hF hi₀,hF hi₁] using hStrict false
  have h1 : dist (f j₀) (r : ℂ) < dist (f j₁) (r : ℂ) := by
    simpa only [hG hj₀, hG hj₁, hTrans, ← dist_eq_norm] using hStrict true
  have h2 : ‖f i₀‖+2*r < ‖f i₂‖ := by simpa only [hF hi₀,hF hi₂] using hFar
  change finiteSegmentSingleSwitch f r (bandNearestPairAtUnfoldedSeparation s z r v A)
  rw [hPair]
  exact finiteSegmentSingleSwitch_of_endpointRanks f hr hi₀ hi₁ hi₂ hj₀ hj₁ h0 h1 h2 hNe

end NHBandPoisson
