module

public import NHBandPoisson.CrossoverArcRestrictionRootBranch
public import NHBandPoisson.Eigenvalues

/-! Near a simple fibre of full degree, the holomorphic branches
exhaust the roots and remain pairwise distinct. -/

@[expose] public noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

set_option maxHeartbeats 1100000 in
theorem exists_analytic_crossoverArcRestrictionPencil_rootEnumeration
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε : ℂ) (z₀ : ℂ × ℂ) :
    let p (z : ℂ × ℂ) := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2
    let R := (p z₀).roots.toFinset
    (p z₀).Separable →
    (∀ᶠ z in 𝓝 z₀, p z≠0 ∧ (p z).natDegree≤(p z₀).natDegree) →
    ∃ e : R → (ℂ × ℂ) → ℂ,
      (∀ i, e i z₀=i.val) ∧ (∀ i, AnalyticAt ℂ (e i) z₀) ∧
      (∀ᶠ z in 𝓝 z₀, (p z).roots.Nodup ∧ Function.Injective (fun i ↦ e i z) ∧
        (p z).roots.toFinset=Finset.univ.image (fun i ↦ e i z)) := by
  intro p R hSep hDegree
  have hData (i : R) :
      ∃ e : (ℂ × ℂ) → ℂ, e z₀=i.val ∧ AnalyticAt ℂ e z₀ ∧
        (∀ᶠ z in 𝓝 z₀, (p z).eval (e z)=0) := by
    have hRoot : (p z₀).eval i.val=0 :=
      (Polynomial.mem_roots hSep.ne_zero).1 (Multiset.mem_toFinset.mp i.property)
    obtain ⟨e,he,hA,hR,hUnique⟩ := exists_analytic_crossoverArcRestrictionPencil_rootBranch
      U V hVU A H η ε z₀.1 z₀.2 i.val hRoot
      (eval_derivative_ne_zero_of_root_separable hSep hRoot)
    exact ⟨e,he,hA,hR⟩
  choose e he hA hR using hData
  refine ⟨e,he,hA,?_⟩
  have hInjective : ∀ᶠ z in 𝓝 z₀, Function.Injective (fun i ↦ e i z) := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ _ ↦ hij
    · have hNe : e i z₀-e j z₀≠0 := by
        rw [he i,he j]
        exact sub_ne_zero.mpr (fun h ↦ hij (Subtype.ext h))
      refine (((hA i).continuousAt.sub (hA j).continuousAt).eventually_ne hNe).mono ?_
      intro z hz heq
      exfalso
      exact hz (sub_eq_zero.mpr heq)
  have hAllRoots : ∀ᶠ z in 𝓝 z₀, ∀ i : R, (p z).eval (e i z)=0 :=
    Filter.eventually_all.mpr hR
  have hCard : R.card=(p z₀).natDegree := by
    unfold R
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hSep)]
    exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  filter_upwards [hDegree,hInjective,hAllRoots] with z hz hInj hRoots
  let S := Finset.univ.image (fun i ↦ e i z)
  have hSub : S⊆(p z).roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz.1).2 (hRoots i))
  have hS : S.card=(p z₀).natDegree := by
    unfold S
    rw [Finset.card_image_of_injective _ hInj,Finset.card_univ,Fintype.card_coe,hCard]
  have hRCard := Multiset.toFinset_card_le (m:=(p z).roots)
  have hRBound : (p z).roots.card≤S.card := by
    rw [hS]
    exact (Polynomial.card_roots' _).trans hz.2
  have hEq : S=(p z).roots.toFinset := Finset.eq_of_subset_of_card_le hSub (hRCard.trans hRBound)
  have hNodup : (p z).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.1
    (le_antisymm hRCard (hRBound.trans_eq (congrArg Finset.card hEq)))
  exact ⟨hNodup,hInj,hEq.symm⟩

end NHBandPoisson
