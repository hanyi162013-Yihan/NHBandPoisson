module

public import NHBandPoisson.PoissonAnnulusGrowth
public import NHBandPoisson.FiniteStrictRanks
public import Mathlib.Data.Nat.Pairing

/-! A measurable enumeration of the active spectral labels in
increasing radial order. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped Topology Classical

namespace NHBandPoisson.PlanarPoissonWindow

def localRadiusRank {m : ℕ} (p : State m) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p.1, if ‖(p.2 i).val‖ < ‖(p.2 j).val‖ then 1 else 0

theorem measurable_localRadiusRank {m : ℕ} (j : ℕ) :
    Measurable (fun p : State m ↦ localRadiusRank p j) := by
  apply measurable_from_prod_countable_right
  intro c
  change Measurable (fun u : ℕ → support m ↦
    ∑ i ∈ Finset.range c, (if ‖(u i).val‖ < ‖(u j).val‖ then 1 else 0 : ℕ))
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_lt
    (continuous_subtype_val.norm.measurable.comp (measurable_pi_apply i))
    (continuous_subtype_val.norm.measurable.comp (measurable_pi_apply j))) measurable_const measurable_const

theorem localRadiusRank_eq_finiteStrictRank {m : ℕ} (p : State m) (j : Fin p.1) :
    localRadiusRank p j.val = finiteStrictRank (fun i : Fin p.1 ↦ ‖(p.2 i.val).val‖) j := by
  rw [finiteStrictRank, Fintype.card_subtype, Finset.card_filter]
  simpa only [localRadiusRank] using (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    (if ‖(p.2 i).val‖ < ‖(p.2 j.val).val‖ then 1 else 0 : ℕ)) p.1).symm

end NHBandPoisson.PlanarPoissonWindow

namespace NHBandPoisson.PlanarPoissonSample

def prefixCount (x : State) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (x i).1

theorem prefixCount_succ (x : State) (m : ℕ) :
    prefixCount x (m + 1) = prefixCount x m + (x m).1 := by
  unfold prefixCount
  rw [Finset.sum_range_succ]

theorem prefixCount_mono (x : State) : Monotone (prefixCount x) :=
  monotone_nat_of_le_succ (fun m ↦ by rw [prefixCount_succ]; exact Nat.le_add_right _ _)

theorem measurable_prefixCount (m : ℕ) : Measurable (fun x : State ↦ prefixCount x m) :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)

theorem prefixCount_unbounded_of_eventually_annulusCount_pos (x : State)
    (h : ∀ᶠ m in atTop, 0 < (x m).1) : ∀ r : ℕ, ∃ m : ℕ, r < prefixCount x (m + 1) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  have hGe (n : ℕ) : n ≤ prefixCount x (M + n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        rw [← Nat.add_assoc, prefixCount_succ]
        have hPos := hM (M + n) (Nat.le_add_right _ _)
        omega
  intro r
  refine ⟨M + r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) ?_⟩
  exact Nat.add_assoc M r 1 ▸ hGe (r + 1)

def labelRadius (x : State) (p : ℕ × ℕ) : ℝ :=
  ‖((x p.1).2 p.2).val‖

def radialLabelRank (x : State) (p : ℕ × ℕ) : ℕ :=
  prefixCount x p.1 + PlanarPoissonWindow.localRadiusRank (x p.1) p.2

theorem measurable_radialLabelRank (p : ℕ × ℕ) :
    Measurable (fun x : State ↦ radialLabelRank x p) :=
  (measurable_prefixCount p.1).add ((PlanarPoissonWindow.measurable_localRadiusRank p.2).comp
    (measurable_pi_apply p.1))

def isRadialRankedLabel (x : State) (r : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 < (x p.1).1 ∧ radialLabelRank x p = r

theorem measurableSet_isRadialRankedLabel (r : ℕ) (p : ℕ × ℕ) :
    MeasurableSet {x : State | isRadialRankedLabel x r p} := by
  change MeasurableSet ({x : State | p.2 < (x p.1).1} ∩ {x : State | radialLabelRank x p = r})
  have hC : Measurable (fun x : State ↦ (x p.1).1) := measurable_fst.comp (measurable_pi_apply p.1)
  exact (measurableSet_lt (measurable_const (a := p.2)) hC).inter
    (measurableSet_eq_fun (measurable_radialLabelRank p) (measurable_const (a := r)))

theorem exists_isRadialRankedLabel (x : State) (r : ℕ)
    (hGrow : ∃ m, r < prefixCount x (m + 1)) (hNorm : Injective (labelRadius x)) :
    ∃ p, isRadialRankedLabel x r p := by
  let m := Nat.find hGrow
  have hHi : r < prefixCount x (m + 1) := Nat.find_spec hGrow
  have hLo : prefixCount x m ≤ r := by
    cases hm : m with
    | zero => simp [prefixCount]
    | succ i =>
        have hlt : i < Nat.find hGrow := by change i < m; omega
        exact le_of_not_gt (Nat.find_min hGrow hlt)
  have hDiff : r - prefixCount x m < (x m).1 := by
    rw [prefixCount_succ] at hHi
    omega
  let f (j : Fin (x m).1) := labelRadius x (m, j.val)
  have hF : Injective f := fun i j h ↦ Fin.ext (congrArg Prod.snd (hNorm h))
  obtain ⟨j, hj⟩ := exists_finiteStrictRank_eq f hF (q := r - prefixCount x m)
    (by simpa only [Fintype.card_fin] using hDiff)
  refine ⟨(m, j.val), j.isLt, ?_⟩
  change prefixCount x m + PlanarPoissonWindow.localRadiusRank (x m) j.val = r
  rw [PlanarPoissonWindow.localRadiusRank_eq_finiteStrictRank, show
    (fun i : Fin (x m).1 ↦ ‖((x m).2 i.val).val‖) = f from rfl, hj]
  omega

def radialLabelExists (r : ℕ) : Set State :=
  {x | ∃ n, isRadialRankedLabel x r (Nat.unpair n)}

theorem measurableSet_radialLabelExists (r : ℕ) : MeasurableSet (radialLabelExists r) := by
  have he : radialLabelExists r = ⋃ n, {x : State | isRadialRankedLabel x r (Nat.unpair n)} := by
    ext x
    simp [radialLabelExists]
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_isRadialRankedLabel r (Nat.unpair n)

def radialLabel (x : State) (r : ℕ) : ℕ × ℕ :=
  if h : x ∈ radialLabelExists r then Nat.unpair (Nat.find h) else (0, 0)

theorem measurable_radialLabel (r : ℕ) : Measurable (fun x : State ↦ radialLabel x r) := by
  let F (x : radialLabelExists r) := Nat.unpair (Nat.find x.property)
  have hF : Measurable F := by
    apply Measurable.find (p := fun n (x : radialLabelExists r) ↦ isRadialRankedLabel x.val r (Nat.unpair n))
      (f := fun n _ ↦ Nat.unpair n) (fun _ ↦ measurable_const)
      (fun n ↦ measurable_subtype_coe (measurableSet_isRadialRankedLabel r _))
  exact hF.dite (g := fun _ ↦ (0, 0)) measurable_const (measurableSet_radialLabelExists r)

theorem isRadialRankedLabel_radialLabel {x : State} {r : ℕ} (h : x ∈ radialLabelExists r) :
    isRadialRankedLabel x r (radialLabel x r) := by
  rw [radialLabel, dite_eq_left h]
  exact Nat.find_spec h

theorem ae_radialLabel_ranked :
    ∀ᵐ x ∂law, ∀ r, isRadialRankedLabel x r (radialLabel x r) := by
  filter_upwards [ae_distinct_label_norms, ae_eventually_annulusCount_pos] with x hNorm hGrow
  intro r
  obtain ⟨p, hp⟩ := exists_isRadialRankedLabel x r
    (prefixCount_unbounded_of_eventually_annulusCount_pos x hGrow r) hNorm
  apply isRadialRankedLabel_radialLabel
  exact ⟨Nat.pair p.1 p.2, by rcases p with ⟨m, j⟩; simpa only [Nat.unpair_pair] using hp⟩

theorem ae_radialLabel_injective : ∀ᵐ x ∂law, Injective (radialLabel x) :=
  ae_radialLabel_ranked.mono fun _x hx i j h ↦ (hx i).2.symm.trans (h ▸ (hx j).2)

end NHBandPoisson.PlanarPoissonSample
