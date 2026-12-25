module

public import NHBandPoisson.PoissonNearestLocationMarks

/-! The increasing radial enumeration gives exactly the atoms of
the Poisson spectral measure and reads its disk counts. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def labelSpectralPoint (x : State) (p : ℕ × ℕ) : ℂ :=
  ((x p.1).2 p.2).val

theorem measurable_labelSpectralPoint (p : ℕ × ℕ) :
    Measurable (fun x : State ↦ labelSpectralPoint x p) :=
  measurable_subtype_coe.comp ((measurable_pi_apply p.2).comp
    (measurable_snd.comp (measurable_pi_apply p.1)))

def radialSpectralPoint (x : State) (j : ℕ) : ℂ :=
  labelSpectralPoint x (radialLabel x j)

theorem measurable_radialSpectralPoint (j : ℕ) :
    Measurable (fun x : State ↦ radialSpectralPoint x j) := by
  let F (p : (ℕ × ℕ) × State) := labelSpectralPoint p.2 p.1
  have hF : Measurable F := measurable_from_prod_countable_right measurable_labelSpectralPoint
  exact hF.comp ((measurable_radialLabel j).prodMk measurable_id)

def activeLabelsEquiv (x : State) :
    (Σ m : ℕ, Fin (x m).1) ≃ {p : ℕ × ℕ // p.2 < (x p.1).1} :=
  ⟨fun p ↦ ⟨(p.1, p.2.val), p.2.isLt⟩,
    fun p ↦ ⟨p.val.1, ⟨p.val.2, p.property⟩⟩,
    fun p ↦ by cases p; rfl, fun p ↦ by cases p; rfl⟩

theorem atoms_eq_sum_radialSpectralPoint (x : State) (hInj : Injective (radialLabel x))
    (hRange : range (radialLabel x) = {p | p.2 < (x p.1).1}) :
    atoms x = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint x j)) := by
  let f (j : ℕ) : {p : ℕ × ℕ // p.2 < (x p.1).1} :=
    ⟨radialLabel x j, by
      show radialLabel x j ∈ {p : ℕ × ℕ | p.2 < (x p.1).1}
      rw [← hRange]
      exact mem_range_self j⟩
  have hfI : Injective f := fun _ _ h ↦ hInj (congrArg Subtype.val h)
  have hfS : Surjective f := by
    intro p
    have hp : p.val ∈ range (radialLabel x) := hRange.symm ▸ p.property
    obtain ⟨j, hj⟩ := hp
    exact ⟨j, Subtype.ext hj⟩
  let e := (Equiv.ofBijective f ⟨hfI, hfS⟩).trans (activeLabelsEquiv x).symm
  ext B hB
  rw [atoms, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  let g (p : Σ m : ℕ, Fin (x m).1) : ℝ≥0∞ := Measure.dirac (labelSpectralPoint x (p.1, p.2.val)) B
  calc
    _ = ∑' m, ∑' j : Fin (x m).1, g ⟨m, j⟩ := by
      congrm ∑' m, ?_
      rw [PlanarPoissonWindow.atoms, Measure.finsetSum_apply, tsum_fintype]
      exact (Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ (Measure.dirac (labelSpectralPoint x (m, j))) B) (x m).1).symm
    _ = ∑' p, g p := (ENNReal.tsum_sigma' g).symm
    _ = ∑' j, g (e j) := (e.tsum_eq g).symm
    _ = _ := rfl

theorem ae_atoms_eq_sum_radialSpectralPoint :
    ∀ᵐ x ∂law, atoms x = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint x j)) := by
  filter_upwards [ae_radialLabel_injective, ae_radialLabel_strictMono_and_range] with x hInj hRange
  exact atoms_eq_sum_radialSpectralPoint x hInj hRange.2

theorem le_radialSpectralPoint_norm_iff_atoms_ball_le (x : State)
    (hOrder : StrictMono (fun j ↦ ‖radialSpectralPoint x j‖))
    (hAtoms : atoms x = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint x j)))
    (k : ℕ) (r : ℝ) : r ≤ ‖radialSpectralPoint x k‖ ↔ atoms x (ball (0 : ℂ) r) ≤ k := by
  rw [hAtoms, Measure.sum_apply _ measurableSet_ball]
  let w (j : ℕ) := radialSpectralPoint x j
  let a (j : ℕ) : ℝ≥0∞ := Measure.dirac (w j) (ball (0 : ℂ) r)
  change r ≤ ‖w k‖ ↔ (∑' j, a j) ≤ k
  have hOne (j : ℕ) (h : ‖w j‖ < r) : a j = 1 :=
    Measure.dirac_apply_of_mem (by simpa only [mem_ball, dist_zero_right] using h)
  have hZero (j : ℕ) (h : r ≤ ‖w j‖) : a j = 0 := by
    have hm : w j ∉ ball (0 : ℂ) r := by simpa only [mem_ball, dist_zero_right, not_lt] using h
    exact (Measure.dirac_apply' _ measurableSet_ball).trans (indicator_of_notMem hm _)
  constructor
  · intro hk
    rw [tsum_eq_sum (s := Finset.range k) (fun j hj ↦ hZero j
      (hk.trans (hOrder.monotone (Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))))))]
    calc
      _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ ↦ prob_le_one
      _ = _ := by simp
  · intro h
    by_contra! hr
    have hLower : ((k + 1 : ℕ) : ℝ≥0∞) ≤ ∑' j, a j := by
      calc
        _ = ∑ _j ∈ Finset.range (k + 1), (1 : ℝ≥0∞) := by simp
        _ = ∑ j ∈ Finset.range (k + 1), a j :=
          Finset.sum_congr rfl fun j hj ↦ (hOne j
            ((hOrder.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_lt hr)).symm
        _ ≤ _ := ENNReal.sum_le_tsum _
    have hlt : (k : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self k
    exact hlt.not_ge (hLower.trans h)

end NHBandPoisson.PlanarPoissonSample
