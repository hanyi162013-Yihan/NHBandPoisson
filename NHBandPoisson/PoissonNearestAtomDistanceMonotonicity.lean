module

public import NHBandPoisson.PoissonNearestAtomDistanceProfile

/-! Along a ray, sharing the nearest atom with the origin is a
decreasing event. The difference of squared distances is affine
along the ray. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set

namespace NHBandPoisson.PlanarPoissonSample

theorem nearestAtomAt_eq_radialSpectralPoint_label (a : ℂ) (p : State) :
    nearestAtomAt a p =
      radialSpectralPoint p (escapingSequenceRankLabel (fun j ↦ dist (radialSpectralPoint p j) a) 0) :=
  sub_add_cancel _ _

theorem dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (a : ℂ) (p : State)
    (hI : Injective (fun j ↦ dist (radialSpectralPoint p j) a))
    (hT : Tendsto (fun j ↦ dist (radialSpectralPoint p j) a) atTop atTop)
    (j : ℕ) (hNe : nearestAtomAt a p ≠ radialSpectralPoint p j) :
    dist (nearestAtomAt a p) a < dist (radialSpectralPoint p j) a := by
  let s (k : ℕ) := dist (radialSpectralPoint p k) a
  let i := escapingSequenceRankLabel s 0
  have hi : escapingSequenceRank s i = 0 := escapingSequenceRank_rankLabel hT hI 0
  rw [nearestAtomAt_eq_radialSpectralPoint_label] at hNe ⊢
  change s i < s j
  rcases lt_trichotomy (s i) (s j) with h | h | h
  · exact h
  · have he : i = j := hI h
    exact (hNe (congrArg (radialSpectralPoint p) he)).elim
  · have hLt := escapingSequenceRank_lt_of_lt hT h
    rw [hi] at hLt
    exact (Nat.not_lt_zero _ hLt).elim

theorem dist_sq_difference_affine_on_real_line (x y : ℂ) (s t : ℝ) :
    t * (dist x (s : ℂ)^2 - dist y (s : ℂ)^2) =
      (t - s) * (dist x (0 : ℂ)^2 - dist y (0 : ℂ)^2) +
        s * (dist x (t : ℂ)^2 - dist y (t : ℂ)^2) := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, sub_zero]
  ring

theorem nearestAtomDistanceProbability_antitoneOn : AntitoneOn nearestAtomDistanceProbability (Ici 0) := by
  intro s hs t _ hst
  rcases eq_or_lt_of_le hst with he | hst'
  · rw [he]
  have s0 : (0 : ℝ) ≤ s := hs
  let E (r : ℝ) := {p | nearestAtomAt 0 p = nearestAtomAt (r : ℂ) p}
  have hFirst (a : ℂ) : ∀ᵐ p ∂law, Injective (fun j ↦ dist (radialSpectralPoint p j) a) ∧
      Tendsto (fun j ↦ dist (radialSpectralPoint p j) a) atTop atTop :=
    (ae_distinct_radialSpectralPoint_distances a).and (ae_tendsto_radialSpectralPoint_dist_atTop a)
  have hImp : ∀ᵐ p ∂law, p ∈ E t → p ∈ E s := by
    filter_upwards [hFirst 0, hFirst (s : ℂ), hFirst (t : ℂ)] with p h0 hS hT hp
    let x := nearestAtomAt 0 p
    let y := nearestAtomAt (s : ℂ) p
    have ht : x = nearestAtomAt (t : ℂ) p := hp
    change x = y
    by_contra hNe
    let j := escapingSequenceRankLabel (fun k ↦ dist (radialSpectralPoint p k) (s : ℂ)) 0
    let i := escapingSequenceRankLabel (fun k ↦ dist (radialSpectralPoint p k) (0 : ℂ)) 0
    have hj : y = radialSpectralPoint p j := nearestAtomAt_eq_radialSpectralPoint_label _ _
    have hi : x = radialSpectralPoint p i := nearestAtomAt_eq_radialSpectralPoint_label _ _
    have hD0 : dist x (0 : ℂ)^2 - dist y (0 : ℂ)^2 < 0 := by
      apply sub_neg.mpr
      apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr
      rw [hj]
      exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint 0 p h0.1 h0.2 j (hj ▸ hNe)
    have hDT : dist x (t : ℂ)^2 - dist y (t : ℂ)^2 < 0 := by
      apply sub_neg.mpr
      apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr
      rw [ht, hj]
      exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (t : ℂ) p hT.1 hT.2 j (fun h ↦ hNe (ht.trans (h.trans hj.symm)))
    have hDS : dist x (s : ℂ)^2 - dist y (s : ℂ)^2 < 0 := by
      have hProd : t * (dist x (s : ℂ)^2 - dist y (s : ℂ)^2) < 0 := by
        rw [dist_sq_difference_affine_on_real_line]
        exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hst') hD0)
          (mul_nonpos_of_nonneg_of_nonpos s0 hDT.le)
      exact neg_of_mul_neg_right hProd (s0.trans hst'.le)
    have hOther : dist y (s : ℂ) < dist x (s : ℂ) := by
      rw [hi]
      exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (s : ℂ) p hS.1 hS.2 i (fun h ↦ hNe ((h.trans hi.symm).symm))
    exact (sub_neg.mp hDS).not_ge ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hOther.le)
  exact ENNReal.toReal_mono (measure_ne_top law (E s)) (measure_mono_ae hImp)

end NHBandPoisson.PlanarPoissonSample
