module

public import NHBandPoisson.PoissonAffineSwitchProcess
public import NHBandPoisson.PoissonSegmentWitnessGrid

/-! A bounded affine segment has a finite radial prefix and a dyadic
grid that witnesses all of its Poisson nearest atoms. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem norm_affineSegmentPoint_le (a u : ℂ) (hu : ‖u‖ = 1) {r t : ℝ} (ht : t ∈ Icc 0 r) :
    ‖a+(t:ℂ)*u‖ ≤ ‖a‖+r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1,hu,mul_one]
  linarith [ht.2]

theorem dist_lt_of_norm_gap_of_norm_le {x y z : ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) (hFar : ‖x‖+2*R < ‖y‖) : dist x z < dist y z := by
  have hx := dist_triangle x 0 z
  have hy := dist_triangle y z 0
  rw [dist_zero_right,dist_zero_left] at hx
  rw [dist_zero_right,dist_zero_right] at hy
  linarith

theorem NoTripleEqualDistanceOnSegment.of_comp_equiv {I J : Type*} {x : I → ℂ} (e : J ≃ I)
    {r : ℝ} (h : NoTripleEqualDistanceOnSegment (x ∘ e) r) :
    NoTripleEqualDistanceOnSegment x r := by
  intro i j k hij hik hjk t ht hDist
  have hi (a b : I) (hNe : a ≠ b) : e.symm a ≠ e.symm b := e.symm.injective.ne hNe
  have h' := h (e.symm i) (e.symm j) (e.symm k) (hi i j hij) (hi i k hik) (hi j k hjk) t ht
  have he : dist (x i) (t:ℂ) = dist (x j) (t:ℂ) → dist (x i) (t:ℂ) ≠ dist (x k) (t:ℂ) := by
    simpa only [Function.comp_apply,e.apply_symm_apply] using (show
      dist ((x ∘ e) (e.symm i)) (t:ℂ) = dist ((x ∘ e) (e.symm j)) (t:ℂ) →
        dist ((x ∘ e) (e.symm i)) (t:ℂ) ≠ dist ((x ∘ e) (e.symm k)) (t:ℂ) from h')
  exact he hDist


namespace PlanarPoissonSample

set_option maxHeartbeats 14000000 in
theorem ae_exists_affinePrefix_witnessGrid_with_normGap (a u : ℂ) (hu : ‖u‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂law, ∃ m : ℕ, 0 < m ∧
      (∀ j, m ≤ j → ‖radialSpectralPoint p 0‖+2*(‖a‖+r) < ‖radialSpectralPoint p j‖) ∧
      let x (i : Fin m) := u⁻¹*(radialSpectralPoint p i.val-a)
      ∃ n : ℕ, ∃ w : ℕ → Fin m,
        (∀ j ≤ 2^n, strictNearestAt x (w j) (dyadicRealSegmentCenter r n j)) ∧
        ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ 2^n, w j = i := by
  let t := dyadicRealSegmentCenter r
  have hTriple : ∀ᵐ p ∂law, NoTripleEqualDistanceOnSegment (orientedRadialSpectralPoint a u p) r :=
    ae_orientedRadialSpectralPoint_of_ae a u hu (measurableSet_noTripleEqualDistanceOnSegment r)
      (ae_no_tripleEqualDistance_on_segment r)
  have hGrid : ∀ᵐ p ∂law, ∀ n j : ℕ,
      Injective (fun i ↦ dist (radialSpectralPoint p i) (a+(t n j:ℂ)*u)) :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ ae_distinct_radialSpectralPoint_distances _
  filter_upwards [ae_exists_radialPrefix_norm_far (‖a‖+r),ae_exists_equiv_translatedRadialSpectralPoint a,
    hTriple,ae_distinct_radialSpectralPoint_distances a,ae_distinct_radialSpectralPoint_distances (a+(r:ℂ)*u),
    hGrid] with p ⟨m,hm,hFar⟩ ⟨e,he⟩ hTriple h0 hR hGrid
  let U (j : ℕ) := u⁻¹*(radialSpectralPoint p j-a)
  let x (i : Fin m) := U i.val
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hUE : orientedRadialSpectralPoint a u p = U ∘ e := by
    funext j
    change u⁻¹*translatedRadialSpectralPoint a p j = _
    rw [he]
    rfl
  have hUTriple : NoTripleEqualDistanceOnSegment U r := by
    apply NoTripleEqualDistanceOnSegment.of_comp_equiv e
    rwa [← hUE]
  have hTripleFin : NoTripleEqualDistanceOnSegment x r := by
    intro i j k hij hik hjk
    exact hUTriple i.val j.val k.val (Fin.val_injective.ne hij) (Fin.val_injective.ne hik) (Fin.val_injective.ne hjk)
  have hD (i : Fin m) (s : ℝ) :
      dist (x i) (s:ℂ) = dist (radialSpectralPoint p i.val) (a+(s:ℂ)*u) :=
    dist_normalizedAffineCoordinates a u _ hu s
  have hFin (s : ℝ) (h : Injective (fun i ↦ dist (radialSpectralPoint p i) (a+(s:ℂ)*u))) :
      Injective (fun i ↦ dist (x i) (s:ℂ)) := by
    intro i j hij
    apply Fin.val_injective
    exact h ((hD i s).symm.trans (hij.trans (hD j s)))
  have h0Fin : Injective (fun i ↦ dist (x i) (0:ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact hFin 0 (by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using h0)
  have hRFin := hFin r hR
  have hGridFin (n j : ℕ) := hFin (t n j) (hGrid n j)
  exact ⟨m,hm,hFar,exists_dyadicWitnessGrid_of_uniqueDistances x hr h0Fin hRFin hTripleFin hGridFin⟩

end PlanarPoissonSample

end NHBandPoisson
