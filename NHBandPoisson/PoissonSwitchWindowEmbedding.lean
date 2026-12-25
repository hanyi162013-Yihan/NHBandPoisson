module

public import NHBandPoisson.PoissonNearestTiePrefix
public import NHBandPoisson.PoissonRestrictionAtomLabels

/-! If the inner disk is nonempty, the larger disk contains every
label that can win on the observation segment. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 12000000 in
theorem exists_switchWindowEmbedding_of_restrictedDisk (p : State) (q : FinitePlanarPoisson.State)
    (a r ρ : ℝ) (hr : 0 ≤ r)
    (hX : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hLocal : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict (ball (a:ℂ) (ρ+2*r)))
    (hHit : ∃ j, dist (radialSpectralPoint p j) (a:ℂ) < ρ) :
    ∃ f : Fin q.1 ↪ ℕ, ∃ j₀ : Fin q.1,
      (radialSpectralPoint p) ∘ f = (fun j : Fin q.1 ↦ q.2 j.val) ∧
      ∀ i ∉ range f, ∀ t ∈ Icc 0 r,
        dist (radialSpectralPoint p (f j₀)-(a:ℂ)) (t:ℂ) <
          dist (radialSpectralPoint p i-(a:ℂ)) (t:ℂ) := by
  let X := radialSpectralPoint p
  let V (j : Fin q.1) := q.2 j.val
  let D := ball (a : ℂ) (ρ+2*r)
  have hV : Injective V ∧ range V = range X ∩ D :=
    finiteActiveLabels_of_restrictedConfiguration p q D hX hA hLocal
  have hE (j : Fin q.1) : ∃ i : ℕ, X i = V j := by
    have h : V j ∈ range X ∩ D := hV.2 ▸ mem_range_self j
    exact h.1
  choose e he using hE
  let f : Fin q.1 ↪ ℕ := ⟨e,fun i j h ↦ hV.1 ((he i).symm.trans ((congrArg X h).trans (he j)))⟩
  have hFV : X ∘ f = V := funext he
  have hIdx (i : ℕ) : i ∈ range f ↔ X i ∈ D := by
    constructor
    · rintro ⟨j,rfl⟩
      have h : V j ∈ range X ∩ D := hV.2 ▸ mem_range_self j
      exact (he j).symm ▸ h.2
    · intro hi
      obtain ⟨j,hj⟩ := hV.2.symm ▸ (show X i ∈ range X ∩ D from ⟨mem_range_self i,hi⟩)
      exact ⟨j,hX ((he j).trans hj)⟩
  obtain ⟨i₀,hi₀⟩ := hHit
  have hiD : X i₀ ∈ D := mem_ball.mpr (hi₀.trans_le (by linarith))
  obtain ⟨j₀,hj₀⟩ := (hIdx i₀).mpr hiD
  let U (i : ℕ) := X i-(a : ℂ)
  have hFar (i : ℕ) (hi : i ∉ range f) (t : ℝ) (ht : t ∈ Icc 0 r) :
      dist (U (f j₀)) (t : ℂ) < dist (U i) (t : ℂ) := by
    apply dist_lt_of_norm_gap_on_segment ht
    have hNear : ‖U (f j₀)‖ < ρ := by
      rw [hj₀]
      simpa only [U,dist_eq_norm] using hi₀
    have hAway : ρ+2*r ≤ ‖U i‖ := by
      have h := not_lt.mp (fun he ↦ hi ((hIdx i).mpr (mem_ball.mpr he)))
      simpa only [U,dist_eq_norm] using h
    linarith
  exact ⟨f,j₀,hFV,hFar⟩

end NHBandPoisson.PlanarPoissonSample
