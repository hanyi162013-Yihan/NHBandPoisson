module

public import NHBandPoisson.PoissonNearestAtomCoincidenceBounds
public import NHBandPoisson.PoissonRadialReadoutFromMatching
public import NHBandPoisson.DiscreteObservationMismatch

/-! Any fixed radial rank eventually selects the same atom as the
center approaches a prescribed offset. This uses the strict neighboring
gaps and the uniform Lipschitz dependence of distances on the center. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 7500000 in
theorem ae_eventually_translatedRadialSpectralPoint_same_atom_of_tendsto
    {a : ℂ} {b : ℕ → ℂ} (hb : Tendsto b atTop (𝓝 a)) :
    ∀ᵐ p ∂law, ∀ q : ℕ, ∀ᶠ n in atTop,
      translatedRadialSpectralPoint (b n) p q + b n = translatedRadialSpectralPoint a p q + a := by
  have hNew : ∀ᵐ p ∂law, ∀ n, (Injective (fun j ↦ dist (radialSpectralPoint p j) (b n))) ∧
      Tendsto (fun j ↦ dist (radialSpectralPoint p j) (b n)) atTop atTop :=
    ae_all_iff.mpr (fun n ↦ (ae_distinct_radialSpectralPoint_distances (b n)).and
      (ae_tendsto_radialSpectralPoint_dist_atTop (b n)))
  filter_upwards [hNew, ae_distinct_radialSpectralPoint_distances a, ae_tendsto_radialSpectralPoint_dist_atTop a,
    ae_translatedRadialSpectralPoint_order_and_atoms a] with p hNewP hI hT hOP q
  let s (j : ℕ) := dist (radialSpectralPoint p j) a
  let L := escapingSequenceRankLabel s
  have hSurj : Surjective L := by
    intro j
    exact ⟨escapingSequenceRank s j, (escapingSequenceRank_injective hT hI) (escapingSequenceRank_rankLabel hT hI _)⟩
  have hOldRank : escapingSequenceRank s (L q) = q := escapingSequenceRank_rankLabel hT hI q
  have hNorm (j : ℕ) : ‖translatedRadialSpectralPoint a p j‖ = s (L j) := (dist_eq_norm _ _).symm
  have hOrder : StrictMono (fun j ↦ s (L j)) := by
    intro j k hjk
    change s (L j) < s (L k)
    rw [← hNorm, ← hNorm]
    exact hOP.1 hjk
  obtain ⟨g, hg, hLo, hHi⟩ := exists_pos_radialRank_gap hOrder q
  filter_upwards [Metric.tendsto_nhds.mp hb (g / 3) (by positivity)] with n hn
  let t (j : ℕ) := dist (radialSpectralPoint p j) (b n)
  have hDist (j : ℕ) : |t j - s j| ≤ dist (b n) a := by
    simpa only [t, s, dist_comm (radialSpectralPoint p j)] using abs_dist_sub_le (b n) a (radialSpectralPoint p j)
  have hRankEq : escapingSequenceRank t (L q) = escapingSequenceRank s (L q) := by
    unfold escapingSequenceRank
    congr 1
    ext j
    obtain ⟨k, rfl⟩ := hSurj j
    change t (L k) < t (L q) ↔ s (L k) < s (L q)
    rcases lt_trichotomy k q with hlt | he | hgt
    · have hS := hOrder hlt
      have hT : t (L k) < t (L q) := by
        linarith only [hLo k hlt, (abs_le.mp (hDist (L k))).2, (abs_le.mp (hDist (L q))).1, hn, hg]
      exact iff_of_true hT hS
    · rw [he]
      simp
    · have hS := hOrder hgt
      have hT : t (L q) < t (L k) := by
        linarith only [hHi k hgt, (abs_le.mp (hDist (L k))).1, (abs_le.mp (hDist (L q))).2, hn, hg]
      exact iff_of_false hT.not_gt hS.not_gt
  have hNewLabel : escapingSequenceRankLabel t q = L q :=
    (escapingSequenceRank_injective (hNewP n).2 (hNewP n).1)
      ((escapingSequenceRank_rankLabel (hNewP n).2 (hNewP n).1 q).trans (hRankEq.trans hOldRank).symm)
  change radialSpectralPoint p (escapingSequenceRankLabel t q) - b n + b n =
    radialSpectralPoint p (L q) - a + a
  simp only [sub_add_cancel, hNewLabel]

theorem tendsto_nearestAtomAt_eq_probability_one {a : ℂ} {b : ℕ → ℂ} (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun n ↦ law.real {p | nearestAtomAt (b n) p = nearestAtomAt a p}) atTop (𝓝 1) := by
  have hZero : Tendsto (fun n ↦ law.real {p | nearestAtomAt (b n) p ≠ nearestAtomAt a p}) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem law
    · intro n
      exact (measurableSet_eq_fun (measurable_nearestAtomAt (b n)) (measurable_nearestAtomAt a)).compl
    · exact (ae_eventually_translatedRadialSpectralPoint_same_atom_of_tendsto hb).mono fun _ hp ↦
        (hp 0).mono fun _ hn ↦ not_not.mpr hn
  have hEq (n : ℕ) : law.real {p | nearestAtomAt (b n) p = nearestAtomAt a p} =
      1 - law.real {p | nearestAtomAt (b n) p ≠ nearestAtomAt a p} := by
    let E := {p | nearestAtomAt (b n) p = nearestAtomAt a p}
    have hE : MeasurableSet E := measurableSet_eq_fun (measurable_nearestAtomAt (b n)) (measurable_nearestAtomAt a)
    have h := measureReal_compl (μ := law) hE
    rw [probReal_univ] at h
    change law.real E = 1 - law.real Eᶜ
    linarith only [h]
  simpa only [hEq, sub_zero] using tendsto_const_nhds.sub hZero

theorem tendsto_nearestAtomAt_eq_probability_zero_of_separation {a b : ℕ → ℂ}
    (hSep : Tendsto (fun n ↦ dist (a n) (b n)) atTop atTop) :
    Tendsto (fun n ↦ law.real {p | nearestAtomAt (a n) p = nearestAtomAt (b n) p}) atTop (𝓝 0) := by
  have hRadius := hSep.atTop_div_const (show (0 : ℝ) < 3 by norm_num)
  have hSquare := (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).comp hRadius
  have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hSquare.const_mul_atTop Real.pi_pos)
  have hU : Tendsto (fun n ↦ 1 - (1 - Real.exp (-(Real.pi * (dist (a n) (b n) / 3)^2)))^2)
      atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((tendsto_const_nhds (x := (1 : ℝ))).sub hExp |>.pow 2)
    simpa only [Function.comp_apply, sub_zero, one_pow, sub_self] using h
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hU
  filter_upwards [hSep.eventually_gt_atTop 0] with n hn
  exact nearestAtomAt_eq_probability_upper _ _ (dist_pos.mp hn)

theorem tendsto_nearestAtomAt_eq_probability_of_tendsto {a b : ℂ} {c d : ℕ → ℂ}
    (hc : Tendsto c atTop (𝓝 a)) (hd : Tendsto d atTop (𝓝 b)) :
    Tendsto (fun n ↦ law.real {p | nearestAtomAt (c n) p = nearestAtomAt (d n) p}) atTop
      (𝓝 (law.real {p | nearestAtomAt a p = nearestAtomAt b p})) := by
  let E n := {p | nearestAtomAt (c n) p = nearestAtomAt (d n) p}
  let D := {p | nearestAtomAt a p = nearestAtomAt b p}
  have hE n : MeasurableSet (E n) :=
    measurableSet_eq_fun (measurable_nearestAtomAt (c n)) (measurable_nearestAtomAt (d n))
  have hD : MeasurableSet D := measurableSet_eq_fun (measurable_nearestAtomAt a) (measurable_nearestAtomAt b)
  have hAS : ∀ᵐ p ∂law, Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, p ∈ E n ↔ p ∈ D := by
    filter_upwards [ae_eventually_translatedRadialSpectralPoint_same_atom_of_tendsto hc,
      ae_eventually_translatedRadialSpectralPoint_same_atom_of_tendsto hd] with p hp hq
    refine ⟨tendsto_const_nhds, ?_⟩
    filter_upwards [hp 0, hq 0] with n hn hn'
    change nearestAtomAt (c n) p = nearestAtomAt (d n) p ↔ nearestAtomAt a p = nearestAtomAt b p
    have h₁ : nearestAtomAt (c n) p = nearestAtomAt a p := hn
    have h₂ : nearestAtomAt (d n) p = nearestAtomAt b p := hn'
    rw [h₁, h₂]
  have h := tendsto_setIntegral_of_ae_eventually_mem_iff law (fun _ ↦ measurable_const (a := (1 : ℝ)))
    hE hD zero_le_one (fun _ _ ↦ by simp) hAS
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using h

theorem continuous_nearestAtomAt_eq_probability :
    Continuous (fun ab : ℂ × ℂ ↦ law.real {p | nearestAtomAt ab.1 p = nearestAtomAt ab.2 p}) := by
  apply continuous_iff_seqContinuous.mpr
  intro f ab hf
  exact tendsto_nearestAtomAt_eq_probability_of_tendsto hf.fst_nhds hf.snd_nhds

end NHBandPoisson.PlanarPoissonSample
