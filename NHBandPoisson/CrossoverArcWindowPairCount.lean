module

public import NHBandPoisson.CrossoverArcShortArcJensen
public import NHBandPoisson.CrossoverArcPinnedCompanion
public import NHBandPoisson.PinSpectralBranches

/-! The factorial count in a window is bounded by the sum of disk
counts of the normalized companion pencils at its roots. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped BigOperators

namespace NHBandPoisson

def crossoverArcWindowRoots (p : ℂ[X]) (D : Set ℂ) : Finset ℂ := by
  classical
  exact p.roots.toFinset.filter (·∈D)

private theorem crossoverArcWindowRoots_mem {p : ℂ[X]} {D : Set ℂ} {u : ℂ}
    (hu : u∈crossoverArcWindowRoots p D) : u∈p.roots.toFinset ∧ u∈D := by
  classical
  exact Finset.mem_filter.mp hu

theorem crossoverArcWindowRootCount_sub_one_le_companion {p : ℂ[X]} {D : Set ℂ} {δ : ℝ}
    (hD : ∀ u∈D,∀ v∈D,‖v-u‖≤δ) {u : ℂ} (hu : u∈crossoverArcWindowRoots p D)
    (hSimple : p.derivative.eval u≠0) :
    (crossoverArcWindowRoots p D).card-1≤
      crossoverArcDiskRootCount δ (crossoverArcPinnedCompanionPolynomial p u) := by
  classical
  let q := crossoverArcPinnedCompanionPolynomial p u
  let S := crossoverArcWindowRoots p D
  let Z := q.roots.toFinset.filter (fun z ↦ ‖z‖≤δ)
  have hp : p≠0 := by rintro rfl; simp at hSimple
  have hRoot (v : ℂ) (hv : v∈S) : p.eval v=0 :=
    (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp (crossoverArcWindowRoots_mem hv).1)
  have hq : q≠0 := by
    intro h
    have h₀ := eval_zero_crossoverArcPinnedCompanionPolynomial p u hSimple
    change q.eval 0=1 at h₀
    simp [h] at h₀
  have hInj : Function.Injective (fun v : ℂ ↦ v-u) := sub_left_injective
  have hSub : (S.erase u).image (fun v ↦ v-u)⊆Z := by
    intro z hz
    obtain ⟨v,hV,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hNe,hv⟩ := Finset.mem_erase.mp hV
    have h := mul_eval_crossoverArcPinnedCompanionPolynomial p u (v-u) (hRoot u hu) hSimple
    rw [add_sub_cancel] at h
    rw [hRoot v hv] at h
    have hEval : q.eval (v-u)=0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hNe))).resolve_left hSimple
    apply Finset.mem_filter.mpr
    refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hEval),?_⟩
    exact hD u (crossoverArcWindowRoots_mem hu).2 v (crossoverArcWindowRoots_mem hv).2
  have hCard : S.card-1≤Z.card := by
    rw [← Finset.card_erase_of_mem hu,← Finset.card_image_of_injective (S.erase u) hInj]
    exact Finset.card_le_card hSub
  have hMultiplicity : Z.card≤∑ z∈Z,q.rootMultiplicity z := by
    calc
      Z.card = ∑ _z∈Z,(1:ℕ) := by simp
      _ ≤ _ := ?_
    apply Finset.sum_le_sum
    intro z hz
    exact Nat.one_le_iff_ne_zero.mpr (by
      have hz' := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
      rwa [← Polynomial.count_roots,Multiset.count_ne_zero])
  exact hCard.trans hMultiplicity

theorem crossoverArcWindowFactorialCount_le_companion {p : ℂ[X]} (hSep : p.Separable)
    {D : Set ℂ} {δ : ℝ} (hD : ∀ u∈D,∀ v∈D,‖v-u‖≤δ) :
    (crossoverArcWindowRoots p D).card*((crossoverArcWindowRoots p D).card-1)≤
      ∑ u∈crossoverArcWindowRoots p D,
        crossoverArcDiskRootCount δ (crossoverArcPinnedCompanionPolynomial p u) := by
  classical
  let S := crossoverArcWindowRoots p D
  have hSum : S.card*(S.card-1)=∑ _u∈S,(S.card-1) := by simp
  change S.card*(S.card-1)≤_
  rw [hSum]
  apply Finset.sum_le_sum
  intro u hu
  have hp : p≠0 := hSep.ne_zero
  have hRoot := (Polynomial.mem_roots hp).mp
    (Multiset.mem_toFinset.mp (crossoverArcWindowRoots_mem hu).1)
  exact crossoverArcWindowRootCount_sub_one_le_companion hD hu
    (eval_derivative_ne_zero_of_root_separable hSep hRoot)

end NHBandPoisson
