module

public import NHBandPoisson.PoissonRadialOrdering
public import NHBandPoisson.PoissonSelectedLocations

/-! The nearest Poisson points, in increasing order of radius, have
independent uniform marks independent of the entire spectral state. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem radialLabelRank_lt_next_prefix {x : State} {p : ℕ × ℕ}
    (hNorm : Injective (labelRadius x)) (hActive : p.2 < (x p.1).1) :
    radialLabelRank x p < prefixCount x (p.1 + 1) := by
  let f (j : Fin (x p.1).1) := labelRadius x (p.1, j.val)
  have hF : Injective f := fun i j h ↦ Fin.ext (congrArg Prod.snd (hNorm h))
  have hR := finiteStrictRank_lt_card f hF (⟨p.2, hActive⟩ : Fin (x p.1).1)
  rw [Fintype.card_fin] at hR
  have he := PlanarPoissonWindow.localRadiusRank_eq_finiteStrictRank (x p.1) ⟨p.2, hActive⟩
  change PlanarPoissonWindow.localRadiusRank (x p.1) p.2 =
    finiteStrictRank f (⟨p.2, hActive⟩ : Fin (x p.1).1) at he
  rw [radialLabelRank, prefixCount_succ, he]
  exact Nat.add_lt_add_left hR _

theorem radialLabelRank_lt_iff_labelRadius_lt {x : State} {p q : ℕ × ℕ}
    (hNorm : Injective (labelRadius x))
    (hUpper : ∀ m j : ℕ, labelRadius x (m, j) < (m : ℝ) + 1)
    (hp : p.2 < (x p.1).1) (hq : q.2 < (x q.1).1) :
    radialLabelRank x p < radialLabelRank x q ↔ labelRadius x p < labelRadius x q := by
  have hSeparated {u v : ℕ × ℕ} (hu : u.2 < (x u.1).1) (hUV : u.1 < v.1) :
      radialLabelRank x u < radialLabelRank x v ∧ labelRadius x u < labelRadius x v := by
    have hP := (prefixCount_mono x) (Nat.succ_le_of_lt hUV)
    have hU := radialLabelRank_lt_next_prefix hNorm hu
    have hV : prefixCount x v.1 ≤ radialLabelRank x v := Nat.le_add_right _ _
    have hAnn : (u.1 : ℝ) + 1 ≤ (v.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hUV
    exact ⟨hU.trans_le (hP.trans hV),
      (hUpper u.1 u.2).trans_le (hAnn.trans ((x v.1).2 v.2).property.1)⟩
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact iff_of_true (hSeparated (v := q) hp h).1 (hSeparated (v := q) hp h).2
  · rcases p with ⟨m, i⟩
    rcases q with ⟨n, j⟩
    change m = n at h
    subst n
    let f (k : Fin (x m).1) := labelRadius x (m, k.val)
    have hF : Injective f := fun a b h ↦ Fin.ext (congrArg Prod.snd (hNorm h))
    have hI := PlanarPoissonWindow.localRadiusRank_eq_finiteStrictRank (x m) ⟨i, hp⟩
    have hJ := PlanarPoissonWindow.localRadiusRank_eq_finiteStrictRank (x m) ⟨j, hq⟩
    change PlanarPoissonWindow.localRadiusRank (x m) i = finiteStrictRank f ⟨i, hp⟩ at hI
    change PlanarPoissonWindow.localRadiusRank (x m) j = finiteStrictRank f ⟨j, hq⟩ at hJ
    simp only [radialLabelRank, hI, hJ, Nat.add_lt_add_iff_left]
    exact finiteStrictRank_lt_iff f hF ⟨i, hp⟩ ⟨j, hq⟩
  · exact iff_of_false (not_lt_of_gt (hSeparated (v := p) hq h).1)
      (not_lt_of_gt (hSeparated (v := p) hq h).2)

theorem ae_labelRadius_lt_annulusUpper :
    ∀ᵐ x ∂law, ∀ m j : ℕ, labelRadius x (m, j) < (m : ℝ) + 1 := by
  rw [ae_all_iff]
  intro m
  exact (measurePreserving_eval_infinitePi PlanarPoissonWindow.law m).quasiMeasurePreserving.ae
    (PlanarPoissonWindow.ae_law_norm_lt_upper m)

theorem ae_radialLabel_strictMono_and_range :
    ∀ᵐ x ∂law, StrictMono (fun i ↦ labelRadius x (radialLabel x i)) ∧
      range (radialLabel x) = {p | p.2 < (x p.1).1} := by
  filter_upwards [ae_radialLabel_ranked, ae_distinct_label_norms, ae_labelRadius_lt_annulusUpper]
    with x hx hNorm hUpper
  have hLT {p q : ℕ × ℕ} (hp : p.2 < (x p.1).1) (hq : q.2 < (x q.1).1) :=
    radialLabelRank_lt_iff_labelRadius_lt hNorm hUpper hp hq
  refine ⟨?_, ?_⟩
  · intro i j hij
    apply (hLT (hx i).1 (hx j).1).mp
    rwa [(hx i).2, (hx j).2]
  · ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact (hx i).1
    · intro hp
      let i := radialLabelRank x p
      refine ⟨i, ?_⟩
      have he : radialLabelRank x (radialLabel x i) = radialLabelRank x p := (hx i).2
      apply hNorm
      apply le_antisymm
      · exact le_of_not_gt (fun h ↦ (not_lt_of_ge he.le) ((hLT hp (hx i).1).mpr h))
      · exact le_of_not_gt (fun h ↦ (not_lt_of_ge he.ge) ((hLT (hx i).1 hp).mpr h))

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson.MarkedPoissonSample

def nearestLocationMarks (x : State) (i : ℕ) : ℝ :=
  let p := PlanarPoissonSample.radialLabel (forgetLocations x) i
  locationArray x p.1 p.2

theorem map_cond_law_nearestLocationMarks {E : Set PlanarPoissonSample.State} (hE : MeasurableSet E) :
    (cond law (forgetLocations ⁻¹' E)).map (fun x ↦ (forgetLocations x, nearestLocationMarks x)) =
      (cond PlanarPoissonSample.law E).prod (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) :=
  map_cond_law_selectedLocations hE PlanarPoissonSample.radialLabel PlanarPoissonSample.measurable_radialLabel
    (cond_absolutelyContinuous.ae_le PlanarPoissonSample.ae_radialLabel_injective)

theorem map_law_nearestLocationMarks :
    law.map (fun x ↦ (forgetLocations x, nearestLocationMarks x)) =
      PlanarPoissonSample.law.prod (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) := by
  simpa only [preimage_univ, cond_univ] using map_cond_law_nearestLocationMarks MeasurableSet.univ

end NHBandPoisson.MarkedPoissonSample
