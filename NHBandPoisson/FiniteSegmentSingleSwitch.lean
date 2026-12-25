module

public import NHBandPoisson.PoissonNearestSegmentTwoAtoms
public import NHBandPoisson.MeasurableFiniteRanks

/-! For any finite spectrum, two strict endpoint winners suffice for
a single change if the third radial rank is outside the competitor disk. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set

namespace NHBandPoisson

open PlanarPoissonSample

theorem score_le_of_finiteTieRank_le {I : Type*} [Fintype I] [LinearOrder I] {s : I → ℝ}
    {i j : I} (h : finiteTieRank s i ≤ finiteTieRank s j) : s i ≤ s j := by
  by_contra! hn
  have hLex : toLex (s j, j) < toLex (s i, i) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hn)
  exact (not_lt_of_ge h) (finiteStrictRank_lt_of_lt (fun a : I ↦ toLex (s a, a)) hLex)

theorem exists_finiteTieRank_eq {I : Type*} [Fintype I] [LinearOrder I]
    (s : I → ℝ) {k : ℕ} (hk : k < Fintype.card I) : ∃ i, finiteTieRank s i = k :=
  exists_finiteStrictRank_eq (fun j : I ↦ toLex (s j,j))
    (fun _ _ h ↦ congrArg (fun v ↦ (ofLex v).2) h) hk

def finiteSegmentSingleSwitch {I : Type*} (x : I → ℂ) (r : ℝ) (p : ℂ × ℂ) : Prop :=
  let c := r*pairBisectorFraction r p
  c ∈ Ioo 0 r ∧ dist p.1 (c : ℂ) = dist p.2 (c : ℂ) ∧
    ∀ t ∈ Icc 0 r,
      (dist p.1 (t : ℂ) < dist p.2 (t : ℂ) ↔ t < c) ∧
      (dist p.2 (t : ℂ) < dist p.1 (t : ℂ) ↔ c < t) ∧
      ∀ i, x i ≠ p.1 → x i ≠ p.2 →
        min (dist p.1 (t : ℂ)) (dist p.2 (t : ℂ)) < dist (x i) (t : ℂ)

theorem finiteSegmentSingleSwitch_of_endpointRanks
    {I : Type*} [Fintype I] [LinearOrder I] (x : I → ℂ) {r : ℝ} (hr : 0 < r)
    {i₀ i₁ i₂ j₀ j₁ : I}
    (hi₀ : finiteTieRank (fun i ↦ ‖x i‖) i₀ = 0)
    (hi₁ : finiteTieRank (fun i ↦ ‖x i‖) i₁ = 1)
    (hi₂ : finiteTieRank (fun i ↦ ‖x i‖) i₂ = 2)
    (hj₀ : finiteTieRank (fun i ↦ dist (x i) (r : ℂ)) j₀ = 0)
    (hj₁ : finiteTieRank (fun i ↦ dist (x i) (r : ℂ)) j₁ = 1)
    (hFirst : ‖x i₀‖ < ‖x i₁‖)
    (hSecond : dist (x j₀) (r : ℂ) < dist (x j₁) (r : ℂ))
    (hFar : ‖x i₀‖+2*r < ‖x i₂‖) (hDiff : x i₀ ≠ x j₀) :
    finiteSegmentSingleSwitch x r (x i₀,x j₀) := by
  let s := fun i ↦ ‖x i‖
  let t := fun i ↦ dist (x i) (r : ℂ)
  have hAt0 {i : I} (hNe : i ≠ i₀) : s i₀ < s i := by
    have hRank : finiteTieRank s i ≠ 0 := fun h ↦ hNe (finiteTieRank_injective s (h.trans hi₀.symm))
    exact hFirst.trans_le (score_le_of_finiteTieRank_le (s := s) (i := i₁) (j := i) (by rw [hi₁]; omega))
  have hAtR {i : I} (hNe : i ≠ j₀) : t j₀ < t i := by
    have hRank : finiteTieRank t i ≠ 0 := fun h ↦ hNe (finiteTieRank_injective t (h.trans hj₀.symm))
    exact hSecond.trans_le (score_le_of_finiteTieRank_le (s := t) (i := j₁) (j := i) (by rw [hj₁]; omega))
  have hNe : i₀ ≠ j₀ := fun h ↦ hDiff (congrArg x h)
  have hPref : (x i₀,x j₀) ∈ distinctNearestPairEligible 0 (r : ℂ) :=
    ⟨by simpa only [dist_zero_right, s] using hAt0 hNe.symm, hAtR hNe⟩
  have hNear : ‖x j₀‖ ≤ ‖x i₀‖+2*r := by
    have h₁ := dist_triangle (x j₀) (r : ℂ) 0
    have h₂ := dist_triangle (x i₀) 0 (r : ℂ)
    rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le] at h₁
    rw [dist_zero_right, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le] at h₂
    exact h₁.trans (by linarith only [h₂,hPref.2])
  have hRank : finiteTieRank s j₀ = 1 := by
    have hz : finiteTieRank s j₀ ≠ 0 := fun h ↦ hNe.symm (finiteTieRank_injective s (h.trans hi₀.symm))
    have hlt : finiteTieRank s j₀ < 2 := by
      by_contra! hn
      have h : s i₂ ≤ s j₀ := score_le_of_finiteTieRank_le (hi₂.symm ▸ hn)
      exact (hFar.trans_le h).not_ge hNear
    omega
  have hCand (i : I) (h₀ : x i ≠ x i₀) (h₁ : x i ≠ x j₀) : s i₂ ≤ s i := by
    have ha : finiteTieRank s i ≠ 0 := fun h ↦ h₀ (congrArg x (finiteTieRank_injective s (h.trans hi₀.symm)))
    have hb : finiteTieRank s i ≠ 1 := fun h ↦ h₁ (congrArg x (finiteTieRank_injective s (h.trans hRank.symm)))
    exact score_le_of_finiteTieRank_le (by rw [hi₂]; omega)
  let c := r*pairBisectorFraction r (x i₀,x j₀)
  have hc := mem_Ioo_pairBisectorFraction hr hPref
  have hc' : c ∈ Ioo 0 r := ⟨mul_pos hr hc.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hc.2 hr⟩
  refine ⟨hc', dist_pairBisectorFraction_eq hr hPref, fun u hu ↦ ?_⟩
  have hSide := dist_lt_on_either_side_pairBisector hr hPref u
  refine ⟨hSide.1,hSide.2,fun i h₀ h₁ ↦ ?_⟩
  have hNorm : ‖x i₀‖+2*r < ‖x i‖ := hFar.trans_le (hCand i h₀ h₁)
  have hA := dist_triangle (x i) (u : ℂ) 0
  have hB := dist_triangle (x i₀) 0 (u : ℂ)
  rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1] at hA
  rw [dist_zero_right, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hu.1] at hB
  refine (min_le_left _ _).trans_lt ?_
  change dist (x i₀) (u : ℂ) < dist (x i) (u : ℂ)
  linarith only [hNorm,hA,hB,hu.2]

end NHBandPoisson
